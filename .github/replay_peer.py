"""Use only the frozen main branch's verifier. No hooks or scripts from a peer checkout."""
from pathlib import Path
import json, os, subprocess, sys, tempfile, re

heads = {
    "802": "66ffb90103589200d0453cf3df6e0683821af75a",
    "896": "7eb46d92d6eb755eca885b3c01c6a5be5d48d10a",
    "912": "f28a0f2f04197ee123d94b338bcb7637f964b5f6",
    "925": "f08662c0ae54bb1dc3dc41a63233aedf24b891ba",
    "934": "295c719acb3680800074c6952a29e8ad2e675bfc"
}
n = sys.argv[1]
sha = heads[n]
base = "70e6f4c52e0cc20cd70afcf9b7919b636da425d5"
def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

git("fetch","--no-tags","origin",f"refs/pull/{n}/head")
assert git("rev-parse","FETCH_HEAD") == sha
merged = git("merge-tree","--write-tree",base,sha)
assert re.fullmatch("[0-9a-f]{40}", merged)
print("FROZEN",n,sha,base,merged)
delta = git("diff","--no-renames","--name-status",base,merged).splitlines()
assert len(delta) == 4 and all(re.fullmatch(r"A\t(?:lean/(?:Examples|GoldbachCircleToolkit)/\w+\.lean|docs/(?:catalog\.d/\w+\.json|attribution\.d/\w+\.md))",d) for d in delta)
with tempfile.TemporaryDirectory() as tmp:
    trusted=Path(tmp)/"trusted"
    tree=Path(tmp)/"tree"
    git("worktree","add","-q","--detach",str(trusted),base)
    subprocess.run(["cp","-a",str(trusted),str(tree)],check=True)
    for d in delta:
        rel=d.split("\t")[1]
        p=tree/rel
        assert not p.exists() and git("ls-tree",merged,"--",rel).startswith("100644 blob ")
        p.write_bytes(subprocess.check_output(["git","show",merged+":"+rel]))
    subprocess.run([sys.executable,"-B",str(trusted/".github/scripts/main_guard.py")],cwd=tree,check=True)
    sys.path.insert(0,str(trusted/"scripts"))
    import ci_pr_gate as gate
    changes=gate.diff_trees(trusted,tree)
    assert len(changes)==4
    g4=gate.run_gate4_math_quality_and_dedup(trusted,tree,changes)
    print("STATIC",g4["status"],g4["problems"])
    g=gate.run_gate5_lean_kernel_replay(tree,changes,Path(os.environ["RUNNER_TEMP"])/"lean-mathlib-env",related_pairs=g4.get("related_pairs"))
    print("REPLAY",json.dumps(g,sort_keys=True))
    assert g["status"]=="PASS" and len(g["audited_modules"])>=2 and g["verified_constants"]>0
