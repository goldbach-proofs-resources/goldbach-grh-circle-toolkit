"""One matched pair on a single Linux runner, using the same scheduler twice."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import threading
import time
from unittest.mock import patch

sys.path.insert(0, str(Path.cwd() / "scripts"))
import ci_pr_gate as gate

sample = json.loads(Path(__file__).with_name("784.json").read_text(encoding="utf8"))
project = Path(os.environ["RUNNER_TEMP"]) / "lean-mathlib-env"
cg = Path("/sys/fs/cgroup")
interval = 0.25


def read_kib(path):
    return {s[0].strip(":"): int(s[1]) for line in path.read_text().splitlines()
            if (s := line.split()) and len(s) >= 3 and s[2] == "kB"}


def memory():
    # A dedicated runner. RSS sums may count the same mapping twice, PSS shares it.
    rss = pss = count = 0
    for comm in Path("/proc").glob("[0-9]*/comm"):
        try:
            if comm.read_text().strip() not in ("lean", "leanchecker"):
                continue
            stat = read_kib(comm.parent / "smaps_rollup")
            rss += stat["Rss"]
            pss += stat["Pss"]
            count += 1
        except (OSError, KeyError):
            continue
    return rss, pss, count, read_kib(Path("/proc/meminfo"))["MemAvailable"]


def summarize(rows):
    assert rows and max(r[2] for r in rows) > 0
    rss, pss, count, free = zip(*rows)
    return dict(samples=len(rows), max_workers_seen=max(count), peak_rss_kib=max(rss),
                peak_pss_kib=max(pss), min_host_available_kib=min(free))


def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def run(tree, jobs):
    os.environ["GOLDBACH_RELATED_JOBS"] = str(jobs)
    stop, active = threading.Event(), threading.Event()
    points, prep = [], []
    timing = {}
    prepare = gate._prepare_related_modules

    def timed(*args, **kwargs):
        start = time.perf_counter()
        timing["budget_at_entry_s"] = round((kwargs.get("compile_end") or args[-1]) - start, 3)
        active.set()
        try:
            return prepare(*args, **kwargs)
        finally:
            active.clear()
            timing["extra_compile_s"] = round(time.perf_counter() - start, 3)

    def poll():
        while not stop.wait(interval):
            building = active.is_set()
            point = memory()
            points.append(point)
            if building and active.is_set():
                prep.append(point)

    thread = threading.Thread(target=poll)
    thread.start()
    c0 = cpu()
    try:
        with patch.object(gate, "_prepare_related_modules", timed):
            result = gate.run_gate5_lean_kernel_replay(
                tree, [{"status": "A", "path": name} for name in sample["lean_files"]],
                project, related_pairs=sample["related_pairs"])
    finally:
        stop.set()
        thread.join()
    print("GATE", jobs, json.dumps(result, sort_keys=True))
    conf = result["related_confirmation"]
    print("PAIRED", json.dumps(dict(jobs=jobs, g5_s=result["elapsed_seconds"],
        advisory_s=conf["elapsed_seconds"], child_cpu_s=round(cpu()-c0, 3),
        whole_gate=summarize(points), extra_compile=summarize(prep), **timing), sort_keys=True))
    assert summarize(prep)["max_workers_seen"] == jobs
    assert result["status"] == "PASS" and not result["problems"]
    assert result["verified_constants"] == sample["verified_constants"]
    for key in ("compiled_modules", "audited_modules"):
        assert sorted(result[key]) == sorted(sample[key])
    for key in ("status", "results", "notes"):
        assert conf[key] == sample["related_confirmation"][key], key
    del result["elapsed_seconds"], conf["elapsed_seconds"]
    return result


assert gate.RELATED_COMPILE_BUDGET_S == 300 and sample["pr"] == 784
print("HOST", os.cpu_count(), read_kib(Path("/proc/meminfo"))["MemTotal"], "KiB", interval, "s")
for name in ("memory.max", "cpu.max"):
    if (cg/name).exists():
        print(name, (cg/name).read_text().strip())
print("SOURCE", hashlib.sha256(Path(gate.__file__).read_bytes()).hexdigest())
print("FROZEN", sample["squash_sha"], sample["squash_tree_sha"])
with tempfile.TemporaryDirectory() as td:
    tree = Path(td) / "sample"
    subprocess.run(["git", "worktree", "add", "--quiet", "--detach", str(tree), sample["squash_sha"]], check=True)
    try:
        actual = subprocess.check_output(["git", "-C", str(tree), "rev-parse", "HEAD^{tree}"], text=True)
        assert actual.strip() == sample["squash_tree_sha"]
        one = run(tree, 1)
        two = run(tree, 2)
        assert one == two
        print("MATCH 784", len(sample["related_pairs"]), "pairs", sample["verified_constants"], "verified")
    finally:
        subprocess.run(["git", "worktree", "remove", "--force", str(tree)], check=True)
