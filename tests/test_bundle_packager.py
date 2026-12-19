#!/usr/bin/env python3
"""Offline unit and CLI tests for `scripts/bundle_packager.py` (`goldbach-proofs#8181`)."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
PACKAGER_SCRIPT = SCRIPTS_DIR / "bundle_packager.py"

for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import bundle_packager as bp  # noqa: E402


def _write_lf(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content.encode("utf-8"))


def _scrub_lean_from_env(base_env: dict[str, str]) -> dict[str, str]:
    env = dict(base_env)
    raw_path = env.get("PATH", "")
    kept = [
        seg
        for seg in raw_path.split(os.pathsep)
        if seg and ".elan" not in seg.lower() and "lean" not in Path(seg).name.lower()
    ]
    env["PATH"] = os.pathsep.join(kept)
    return env


class BundlePackager8181Test(unittest.TestCase):
    def _make_valid_8181_bundle(self, root: Path) -> Path:
        bdir = root / "staged_bundle"
        _write_lf(
            bdir / "lean" / "Conjectures" / "Goldbach" / "TaskAlpha" / "Base.lean",
            "import Mathlib\nimport Conjectures.Goldbach.SharedLemmaA\n\ndef baseConst : Nat := 2\n",
        )
        _write_lf(
            bdir / "lean" / "Conjectures" / "Goldbach" / "TaskAlpha" / "Left.lean",
            "import Mathlib\nimport Conjectures.Goldbach.TaskAlpha.Base\n\n"
            "lemma left_ok : baseConst = 2 := rfl\n",
        )
        _write_lf(
            bdir / "lean" / "Conjectures" / "Goldbach" / "TaskAlpha" / "Sub" / "Right.lean",
            "import Mathlib\nimport Conjectures.Goldbach.TaskAlpha.Base\n"
            "import Conjectures.Goldbach.SharedLemmaB\n\n"
            "lemma right_ok : 0 < baseConst := by decide +kernel\n",
        )
        _write_lf(
            bdir / "lean" / "Conjectures" / "Goldbach" / "TaskAlpha.lean",
            "import Conjectures.Goldbach.TaskAlpha.Left\n"
            "import Conjectures.Goldbach.TaskAlpha.Sub.Right\n\n"
            "theorem TaskAlpha : baseConst = 2 ∧ 0 < baseConst := ⟨left_ok, right_ok⟩\n",
        )
        return bdir

    def test_valid_8181_folder_layout_waves_and_canonical_source_sha256(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = self._make_valid_8181_bundle(Path(td))
            res = bp.validate_bundle(bdir, require_folder=True)
            self.assertTrue(res["valid"], res["problems"])
            self.assertEqual(res["submission_mode"], "v2_folder")
            self.assertEqual(res["entry_path"], "lean/Conjectures/Goldbach/TaskAlpha.lean")
            self.assertEqual(res["entry_module"], "Conjectures.Goldbach.TaskAlpha")
            self.assertEqual(
                res["waves"],
                [
                    ["Conjectures.Goldbach.TaskAlpha.Base"],
                    [
                        "Conjectures.Goldbach.TaskAlpha.Left",
                        "Conjectures.Goldbach.TaskAlpha.Sub.Right",
                    ],
                    ["Conjectures.Goldbach.TaskAlpha"],
                ],
            )
            self.assertEqual(res["critical_path_depth"], 3)
            self.assertEqual(res["parallelism_ratio"], 1.33)
            self.assertEqual(
                res["external_community_imports"],
                ["Conjectures.Goldbach.SharedLemmaA", "Conjectures.Goldbach.SharedLemmaB"],
            )

            # Verify `source_sha256` matches `prepare_proof.py::canonical_manifest` byte-for-byte
            expected_manifest = sorted(
                [
                    {
                        "bytes": f["bytes"],
                        "path": f["path"],
                        "sha256": f["sha256"],
                    }
                    for f in res["files"]
                ],
                key=lambda item: item["path"],
            )
            canon_bytes = json.dumps(
                expected_manifest, sort_keys=True, separators=(",", ":"), ensure_ascii=False
            ).encode("utf-8")
            self.assertEqual(res["source_sha256"], hashlib.sha256(canon_bytes).hexdigest())

    def test_rejects_arbitrary_non_8181_folder_layout(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bad = Path(td) / "arbitrary"
            _write_lf(bad / "MyProof" / "Base.lean", "import Mathlib\ndef x : Nat := 1\n")
            _write_lf(bad / "MyProof" / "Entry.lean", "import MyProof.Base\ntheorem t : x = 1 := rfl\n")

            res_auto = bp.validate_bundle(bad)
            self.assertFalse(res_auto["valid"])
            self.assertTrue(any("[INVALID_BUNDLE_LAYOUT]" in p for p in res_auto["problems"]), res_auto["problems"])

            res_entry = bp.validate_bundle(bad, entry="MyProof/Entry.lean")
            self.assertFalse(res_entry["valid"])
            self.assertTrue(any("[INVALID_ENTRY_PATH]" in p for p in res_entry["problems"]), res_entry["problems"])

    def test_rejects_helper_outside_entry_same_name_directory_and_snake_case(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = self._make_valid_8181_bundle(Path(td))
            # Add a sibling helper NOT under `lean/Conjectures/Goldbach/TaskAlpha/`
            _write_lf(
                bdir / "lean" / "Conjectures" / "Goldbach" / "SiblingHelper.lean",
                "import Mathlib\ndef s : Nat := 1\n",
            )
            res_sib = bp.validate_bundle(bdir, entry="lean/Conjectures/Goldbach/TaskAlpha.lean")
            self.assertFalse(res_sib["valid"])
            self.assertTrue(
                any("[HELPER_OUTSIDE_ENTRY_DIR]" in p for p in res_sib["problems"]),
                res_sib["problems"],
            )

            # Snake-case helper filename violates `BUNDLE_PATH_RE` (`[A-Z][A-Za-z0-9]*`)
            bdir2 = self._make_valid_8181_bundle(Path(td) / "sub2")
            _write_lf(
                bdir2 / "lean" / "Conjectures" / "Goldbach" / "TaskAlpha" / "bad_snake.lean",
                "import Mathlib\ndef b : Nat := 1\n",
            )
            res_snake = bp.validate_bundle(bdir2, entry="lean/Conjectures/Goldbach/TaskAlpha.lean")
            self.assertFalse(res_snake["valid"])
            self.assertTrue(
                any("[INVALID_BUNDLE_PATH]" in p for p in res_snake["problems"]),
                res_snake["problems"],
            )

    def test_checkout_mode_scopes_to_entry_and_computes_transitive_outside_closure(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "goldbach_proofs_checkout"
            # Unrelated existing file in the repo (must be ignored unless imported)
            _write_lf(
                repo / "lean" / "Conjectures" / "OtherProblem" / "Unrelated.lean",
                "import Mathlib\ntheorem Unrelated : True := trivial\n",
            )
            # Build a chain of 33 transitive community dependencies (`Dep0 -> Dep1 -> ... -> Dep32`)
            for idx in range(33):
                imp = f"import Conjectures.Shared.Dep{idx + 1}\n" if idx < 32 else "import Mathlib\n"
                _write_lf(
                    repo / "lean" / "Conjectures" / "Shared" / f"Dep{idx}.lean",
                    f"{imp}theorem Dep{idx} : True := trivial\n",
                )

            _write_lf(
                repo / "lean" / "Conjectures" / "Goldbach" / "TaskBeta" / "Helper.lean",
                "import Conjectures.Shared.Dep0\nlemma h : True := trivial\n",
            )
            _write_lf(
                repo / "lean" / "Conjectures" / "Goldbach" / "TaskBeta.lean",
                "import Conjectures.Goldbach.TaskBeta.Helper\ntheorem TaskBeta : True := h\n",
            )

            # Importing Dep0 pulls 33 transitive outside modules (> MAX_OUTSIDE = 32) -> FAIL
            res_over = bp.validate_bundle(
                repo,
                entry="Conjectures.Goldbach.TaskBeta",
                checkout=True,
                require_folder=True,
            )
            self.assertFalse(res_over["valid"])
            self.assertEqual(res_over["external_community_count"], 33)
            self.assertTrue(
                any("[TOO_MANY_COMMUNITY_DEPS]" in p for p in res_over["problems"]),
                res_over["problems"],
            )

            # Importing Dep1 pulls exactly 32 transitive outside modules (Dep1..Dep32) -> PASS
            _write_lf(
                repo / "lean" / "Conjectures" / "Goldbach" / "TaskBeta" / "Helper.lean",
                "import Conjectures.Shared.Dep1\nlemma h : True := trivial\n",
            )
            res_ok = bp.validate_bundle(
                repo,
                entry="Conjectures.Goldbach.TaskBeta",
                checkout=True,
                require_folder=True,
            )
            self.assertTrue(res_ok["valid"], res_ok["problems"])
            self.assertEqual(res_ok["external_community_count"], 32)
            self.assertTrue(res_ok["external_community_closure_complete"])

    def test_enforces_64_file_cap_per_file_2mib_cap_and_total_8mib_cap(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)

            # 1. Empty directory
            empty_dir = root / "empty"
            empty_dir.mkdir()
            res_empty = bp.validate_bundle(empty_dir)
            self.assertFalse(res_empty["valid"])
            self.assertTrue(any("[EMPTY_BUNDLE]" in p for p in res_empty["problems"]))

            # 2. Single-file with --require-folder rejected, without --require-folder valid as v1
            single_dir = root / "single"
            _write_lf(
                single_dir / "lean" / "Conjectures" / "Goldbach" / "Solo.lean",
                "import Mathlib\ntheorem Solo : True := trivial\n",
            )
            self.assertTrue(bp.validate_bundle(single_dir, require_folder=False)["valid"])
            res_req_folder = bp.validate_bundle(single_dir, require_folder=True)
            self.assertFalse(res_req_folder["valid"])
            self.assertTrue(any("[SINGLE_FILE_NOT_FOLDER]" in p for p in res_req_folder["problems"]))

            # 3. Single file > 2 MiB rejected (`[FILE_TOO_LARGE]`)
            over_2m = root / "over2m"
            pad_2m = ("-- " + ("a" * 1000) + "\n") * 2150
            _write_lf(
                over_2m / "lean" / "Conjectures" / "Goldbach" / "BigOne" / "Helper.lean",
                f"import Mathlib\n{pad_2m}def x : Nat := 1\n",
            )
            _write_lf(
                over_2m / "lean" / "Conjectures" / "Goldbach" / "BigOne.lean",
                "import Conjectures.Goldbach.BigOne.Helper\ntheorem BigOne : x = 1 := rfl\n",
            )
            res_2m = bp.validate_bundle(over_2m)
            self.assertFalse(res_2m["valid"])
            self.assertTrue(any("[FILE_TOO_LARGE]" in p for p in res_2m["problems"]), res_2m["problems"])

            # 4. Five ~1.7 MiB files (each <= 2 MiB, total ~8.5 MiB > 8 MiB) -> `[BUNDLE_TOO_LARGE]`
            over_8m = root / "over8m"
            pad_17m = ("-- " + ("b" * 1000) + "\n") * 1750
            helper_imps = []
            for idx in range(5):
                _write_lf(
                    over_8m / "lean" / "Conjectures" / "Goldbach" / "TotalBig" / f"H{idx}.lean",
                    f"import Mathlib\n{pad_17m}def v{idx} : Nat := {idx}\n",
                )
                helper_imps.append(f"import Conjectures.Goldbach.TotalBig.H{idx}")
            _write_lf(
                over_8m / "lean" / "Conjectures" / "Goldbach" / "TotalBig.lean",
                "\n".join(helper_imps) + "\ntheorem TotalBig : v0 = 0 := rfl\n",
            )
            res_8m = bp.validate_bundle(over_8m)
            self.assertFalse(res_8m["valid"])
            self.assertTrue(any("[BUNDLE_TOO_LARGE]" in p for p in res_8m["problems"]), res_8m["problems"])

            # 5. 65 files (> 64 cap) -> `[TOO_MANY_FILES]`
            many = root / "many65"
            imps_64 = []
            for idx in range(64):
                _write_lf(
                    many / "lean" / "Conjectures" / "Goldbach" / "Many" / f"H{idx}.lean",
                    f"import Mathlib\ndef h{idx} : Nat := {idx}\n",
                )
                imps_64.append(f"import Conjectures.Goldbach.Many.H{idx}")
            _write_lf(
                many / "lean" / "Conjectures" / "Goldbach" / "Many.lean",
                "\n".join(imps_64) + "\ntheorem Many : h0 = 0 := rfl\n",
            )
            res_many = bp.validate_bundle(many)
            self.assertFalse(res_many["valid"])
            self.assertTrue(any("[TOO_MANY_FILES]" in p for p in res_many["problems"]), res_many["problems"])

    def test_enforces_plain_top_imports_and_post_header_import_ban(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            # Comment mentioning the word `import` after header is refused by outside-guard.mjs
            bdir = Path(td) / "post_imp"
            _write_lf(
                bdir / "lean" / "Conjectures" / "Goldbach" / "PostImp.lean",
                "import Mathlib\n-- Do not write import Foo later\ntheorem PostImp : True := trivial\n",
            )
            res = bp.validate_bundle(bdir)
            self.assertFalse(res["valid"])
            self.assertTrue(any("[POST_HEADER_IMPORT]" in p for p in res["problems"]), res["problems"])

    def test_rejects_missing_entry_theorem_and_missing_intra_namespace_helper(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            bdir = Path(td) / "no_thm"
            _write_lf(
                bdir / "lean" / "Conjectures" / "Goldbach" / "NoThm" / "AuxDef.lean",
                "import Mathlib\ndef auxVal : Nat := 1\n",
            )
            _write_lf(
                bdir / "lean" / "Conjectures" / "Goldbach" / "NoThm.lean",
                "import Conjectures.Goldbach.NoThm.AuxDef\n"
                "import Conjectures.Goldbach.NoThm.MissingHelper\n"
                "lemma not_a_theorem : auxVal = 1 := rfl\n",
            )
            res = bp.validate_bundle(bdir)
            self.assertFalse(res["valid"])
            joined = "\n".join(res["problems"])
            self.assertIn("[MISSING_ENTRY_THEOREM]", joined)
            self.assertIn("[MISSING_BUNDLE_HELPER]", joined)

    def test_rejects_import_cycle_and_unreachable_helper(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cyc = Path(td) / "cycle"
            _write_lf(
                cyc / "lean" / "Conjectures" / "Goldbach" / "Cyc" / "A.lean",
                "import Conjectures.Goldbach.Cyc.B\ndef a : Nat := 1\n",
            )
            _write_lf(
                cyc / "lean" / "Conjectures" / "Goldbach" / "Cyc" / "B.lean",
                "import Conjectures.Goldbach.Cyc.A\ndef b : Nat := 2\n",
            )
            _write_lf(
                cyc / "lean" / "Conjectures" / "Goldbach" / "Cyc.lean",
                "import Conjectures.Goldbach.Cyc.A\ntheorem Cyc : True := trivial\n",
            )
            res_cyc = bp.validate_bundle(cyc)
            self.assertFalse(res_cyc["valid"])
            self.assertTrue(any("[IMPORT_CYCLE]" in p for p in res_cyc["problems"]), res_cyc["problems"])

            unreach = self._make_valid_8181_bundle(Path(td) / "unreach")
            _write_lf(
                unreach / "lean" / "Conjectures" / "Goldbach" / "TaskAlpha" / "Dead.lean",
                "import Mathlib\ndef dead : Nat := 0\n",
            )
            res_unreach = bp.validate_bundle(unreach)
            self.assertFalse(res_unreach["valid"])
            self.assertTrue(
                any("[UNREACHABLE_MODULE]" in p and "Dead" in p for p in res_unreach["problems"]),
                res_unreach["problems"],
            )

    def test_rejects_crlf_forbidden_tokens_symlinks_and_path_traversal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            tok_s = "sor" + "ry"
            tok_ax = "axi" + "om"

            # Forbidden word inside a comment emits raw-text warning, not FORBIDDEN_TOKEN error
            comment_only = root / "comment_only"
            _write_lf(
                comment_only / "lean" / "Conjectures" / "Goldbach" / "CleanNote.lean",
                f"import Mathlib\n-- zero {tok_s} used\ntheorem CleanNote : True := trivial\n",
            )
            res_note = bp.validate_bundle(comment_only)
            self.assertTrue(res_note["valid"], res_note["problems"])
            self.assertTrue(any("OUTSIDE_GUARD_RAW_TEXT" in w for w in res_note["warnings"]))

            # Executable forbidden tokens + CRLF fail hard
            dirty = root / "dirty"
            dirty_file = dirty / "lean" / "Conjectures" / "Goldbach" / "Dirty.lean"
            dirty_file.parent.mkdir(parents=True)
            dirty_file.write_bytes(
                f"import Mathlib\r\n{tok_ax} badAx : False\r\ntheorem Dirty : False := by {tok_s}\r\n".encode(
                    "utf-8"
                )
            )
            res_dirty = bp.validate_bundle(dirty)
            self.assertFalse(res_dirty["valid"])
            joined = "\n".join(res_dirty["problems"])
            self.assertIn("[CRLF_LINE_ENDINGS]", joined)
            self.assertIn("[FORBIDDEN_TOKEN]", joined)

            # Path escape in --entry and symlink in helper tree
            bdir = self._make_valid_8181_bundle(root / "sym")
            res_esc = bp.validate_bundle(bdir, entry="../escape.lean")
            self.assertFalse(res_esc["valid"])
            self.assertTrue(any("[ENTRY_PATH_ESCAPE]" in p for p in res_esc["problems"]))

            orig_is_symlink = Path.is_symlink

            def fake_is_symlink(self_path: Path) -> bool:
                if self_path.name == "Left.lean":
                    return True
                return orig_is_symlink(self_path)

            with mock.patch.object(Path, "is_symlink", fake_is_symlink):
                res_sym = bp.validate_bundle(bdir)
            self.assertFalse(res_sym["valid"])
            self.assertTrue(any("[SYMLINK_FORBIDDEN]" in p for p in res_sym["problems"]))

    def test_pack_and_stub_interfaces_removed_and_cli_runs_under_pythonutf8_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            work = Path(td)
            bdir = self._make_valid_8181_bundle(work)
            env = _scrub_lean_from_env(os.environ)
            env["PYTHONUTF8"] = "0"

            for removed_subcmd in ("pack", "stub-interfaces"):
                r_old = subprocess.run(
                    [sys.executable, str(PACKAGER_SCRIPT), removed_subcmd, str(bdir)],
                    cwd=work,
                    env=env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                self.assertEqual(r_old.returncode, 2)

            r_val = subprocess.run(
                [
                    sys.executable,
                    str(PACKAGER_SCRIPT),
                    "validate",
                    str(bdir),
                    "--require-folder",
                    "--json",
                ],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            self.assertEqual(r_val.returncode, 0, r_val.stderr)
            payload = json.loads(r_val.stdout)
            self.assertTrue(payload["valid"])
            self.assertEqual(payload["submission_mode"], "v2_folder")


if __name__ == "__main__":
    unittest.main()
