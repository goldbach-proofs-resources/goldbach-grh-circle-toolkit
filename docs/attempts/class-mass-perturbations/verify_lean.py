"""Rebuild the Lean components of the class-mass perturbation note and audit their axioms."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
TOOLKIT_LEAN = HERE.parents[2] / "lean"
TOOLKIT_IMPORTS = ("FareySobolevKit", "ContinuousParsevalTrigKit", "ClassMassPerturbations")
LEAN_VERSION = "4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path, help="Lean project with the locked Mathlib cache")
    parser.add_argument("--lake", default="lake", help="path to the locked Lake executable")
    args = parser.parse_args()
    project = args.project.resolve()
    lake = shutil.which(args.lake)
    if lake is None:
        parser.error("Lake was not found. Pass --lake with its path.")

    toolchain = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    if toolchain != f"leanprover/lean4:v{LEAN_VERSION}":
        raise SystemExit(f"Unexpected project toolchain: {toolchain}")
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(pkg for pkg in manifest["packages"] if pkg["name"] == "mathlib")
    mathlib_dir = project / manifest["packagesDir"] / "mathlib"
    revision = subprocess.check_output(
        ["git", "-C", str(mathlib_dir), "rev-parse", "HEAD"], encoding="utf-8",
    ).strip()
    if mathlib["rev"] != MATHLIB_COMMIT or revision != MATHLIB_COMMIT:
        raise SystemExit(f"Expected locked Mathlib {MATHLIB_COMMIT}, found {revision}")

    env = dict(os.environ, PYTHONUTF8="1")
    env.pop("LEAN_PATH", None)
    probe = "import json, os, shutil; print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH']]))"
    lean, search = json.loads(subprocess.check_output(
        [lake, "env", sys.executable, "-c", probe], cwd=project, env=env, encoding="utf-8",
    ))
    if lean is None:
        raise SystemExit("Lake did not provide a Lean executable")
    version = subprocess.check_output([lean, "--version"], cwd=project, env=env, encoding="utf-8").strip()
    if f"version {LEAN_VERSION}," not in version or LEAN_COMMIT not in version:
        raise SystemExit(f"Unexpected Lean executable: {version}")
    print(f"{version}. Mathlib {revision}", flush=True)

    audit = json.loads((HERE / "lean-audit.json").read_text(encoding="utf-8"))
    if set(audit) != {p.stem for p in HERE.glob("*.lean")}:
        raise SystemExit("The audit manifest must list every Lean file in this directory")
    with TemporaryDirectory(prefix="class-mass-lean-") as temporary:
        build = Path(temporary)
        env["LEAN_PATH"] = str(build) + os.pathsep + search
        (build / "GoldbachCircleToolkit").mkdir()
        for name in TOOLKIT_IMPORTS:
            relative = Path("GoldbachCircleToolkit") / f"{name}.lean"
            subprocess.run(
                [lean, "-DwarningAsError=true", "-R", str(TOOLKIT_LEAN),
                 "-o", str((build / relative).with_suffix(".olean")), str(TOOLKIT_LEAN / relative)],
                cwd=project, env=env, check=True,
            )
        for name in audit:
            source = HERE / f"{name}.lean"
            print(f"Building {name}", flush=True)
            subprocess.run(
                [lean, "-DwarningAsError=true", "-R", str(HERE), "-o", str(build / f"{name}.olean"), str(source)],
                cwd=project, env=env, check=True,
            )
        probe_file = build / "CheckAxioms.lean"
        symbols = [symbol for module_symbols in audit.values() for symbol in module_symbols]
        probe_file.write_text(
            "".join(f"import {module}\n" for module in audit)
            + "".join(f"#print axioms {symbol}\n" for symbol in symbols),
            encoding="utf-8", newline="\n",
        )
        output = subprocess.check_output(
            [lean, "-DwarningAsError=true", str(probe_file)], cwd=project, env=env, encoding="utf-8",
        )
        print(output, end="")
        for symbol in symbols:
            name = re.escape(f"'{symbol}'")
            report = re.search(rf"{name} depends on axioms:\s*\[([^\]]*)\]", output)
            if report is not None and {a.strip() for a in report[1].split(",") if a.strip()} <= ALLOWED:
                continue
            if re.search(rf"{name} does not depend on any axioms", output):
                continue
            raise SystemExit(f"Unexpected or missing axiom report for {symbol}")
    print(f"Verified {len(audit)} modules and audited {len(symbols)} declarations.")


if __name__ == "__main__":
    main()
