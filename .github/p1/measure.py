"""Branch-only experiment, using only already merged Lean sources and frozen public pairs."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

root = Path.cwd()
sys.path.insert(0, str(root / "scripts"))
import ci_pr_gate as gate

p = json.loads(Path(__file__).with_name(sys.argv[1] + ".json").read_text(encoding="utf8"))
project = Path(os.environ["RUNNER_TEMP"]) / "lean-mathlib-env"
with tempfile.TemporaryDirectory() as tmp:
    tree = Path(tmp) / "sample"
    subprocess.run(["git", "worktree", "add", "--quiet", "--detach", str(tree), p["squash_sha"]], check=True)
    try:
        assert subprocess.check_output(["git", "-C", str(tree), "rev-parse", "HEAD^{tree}"], text=True).strip() == p["squash_tree_sha"]
        changes = [{"status": "A", "path": f} for f in p["lean_files"]]
        print("Frozen inputs", p["pr"], p["squash_sha"], p["squash_tree_sha"], len(p["related_pairs"]))
        g = gate.run_gate5_lean_kernel_replay(tree, changes, project, related_pairs=p["related_pairs"])
        print("P1_RESULT", json.dumps(g, sort_keys=True))
        assert g["status"] == "PASS" and not g["problems"]
        assert g["verified_constants"] == p["verified_constants"]
        for k in ("audited_modules", "compiled_modules"):
            assert sorted(g[k]) == sorted(p[k])
        for k in ("status", "results", "notes"):
            assert g["related_confirmation"][k] == p["related_confirmation"][k], k
    finally:
        subprocess.run(["git","worktree","remove","--force",str(tree)],check=True)
