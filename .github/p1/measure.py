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
        import resource
        import threading
        import hashlib
        original = Path(tmp) / "baseline"
        subprocess.run(["git","worktree","add","--quiet","--detach",str(original),"70e6f4c52e0cc20cd70afcf9b7919b636da425d5"],check=True)
        baseline = gate._load_module_from(original / "scripts/ci_pr_gate.py", "baseline")
        print("CPUs", os.cpu_count(), "gate source", hashlib.sha256(Path(gate.__file__).read_bytes()).hexdigest())
        def measure(kind):
            impl = baseline if kind == "old" else gate
            peak = [0,0]
            stop = threading.Event()
            def sample():
                while not stop.wait(0.5):
                    procs, pss = 0, 0
                    for comm in Path("/proc").glob("[0-9]*/comm"):
                        try:
                            if comm.read_text().strip() not in ("lean", "leanchecker"):
                                continue
                            stat = (comm.parent / "smaps_rollup").read_text().splitlines()
                            pss += sum(int(x.split()[1]) for x in stat if x.startswith("Pss:"))
                            procs += 1
                        except OSError:
                            continue
                    peak[0] = max(peak[0], pss)
                    peak[1] = max(peak[1], procs)
            sampler = threading.Thread(target=sample, daemon=True)
            sampler.start()
            def cpu():
                r = resource.getrusage(resource.RUSAGE_CHILDREN)
                return r.ru_utime + r.ru_stime
            start = cpu()
            try:
                g = impl.run_gate5_lean_kernel_replay(tree, changes, project, related_pairs=p["related_pairs"])
            finally:
                stop.set()
                sampler.join()
            print("P1_RESULT", p["pr"], kind, "cpu", round(cpu()-start,2), "peak_pss_kib", peak[0],
                  "processes", peak[1], "wall", g.get("elapsed_seconds"),
                  "advisory", g.get("related_confirmation",{}).get("elapsed_seconds"), "verified", g["verified_constants"])
            print("GATE", json.dumps(g, sort_keys=True))
            assert g["status"] == "PASS" and not g["problems"]
            assert g["verified_constants"] == p["verified_constants"]
            for k in ("audited_modules", "compiled_modules"):
                assert sorted(g[k]) == sorted(p[k])
            for k in ("status", "results", "notes"):
                assert g["related_confirmation"][k] == p["related_confirmation"][k], k
            del g["elapsed_seconds"], g["related_confirmation"]["elapsed_seconds"]
            return g
        sequence = ["new","old"] if p["pr"] == 784 else ["old","new","new","old"]
        reports = [measure(impl) for impl in sequence]
        assert all(g == reports[0] for g in reports)
        print("RECEIPTS MATCH", p["pr"], len(p["related_pairs"]), "pairs", len(reports), "runs")
    finally:
        subprocess.run(["git","worktree","remove","--force",str(tree)],check=True)
