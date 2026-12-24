import json, os, sys, subprocess, time, tempfile, re, statistics
from pathlib import Path

name = sys.argv[1]
source = Path(f"lean/GoldbachCircleToolkit/{name}.lean").read_text(encoding="utf-8")
project = Path(os.environ["RUNNER_TEMP"]) / "lean-mathlib-env"
base = "70e6f4c52e0cc20cd70afcf9b7919b636da425d5"
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    (work / "lean").symlink_to(project)
    path = work / "path.txt"
    path.write_text(subprocess.check_output(["lake","env","python3","-c","import os;print(os.environ['LEAN_PATH'])"],cwd=project,text=True).strip())
    old = work / "old.py"
    old.write_bytes(subprocess.check_output(["git","show",base+":scripts/compile_fast.py"]))
    env = dict(os.environ, PYTHONPATH=str(Path("scripts").resolve()))
    src = work / f"{name}.lean"
    def run(mode):
        args = [sys.executable,"-B",str(old if mode=="legacy" else Path("scripts/compile_fast.py")),str(src),"--repo",str(work),"--cache-lean-path",str(path)]
        args.extend(["--","--json"] if mode=="legacy" else ["--stream-diagnostics"])
        t=time.perf_counter()
        first=None
        records=[]
        with subprocess.Popen(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True) as p:
            for line in p.stdout:
                if not line.startswith("{"):
                    if line.startswith("[compile_fast]"):
                        print(line.strip())
                    continue
                msg=json.loads(line)
                if msg["severity"]=="error" and first is None:
                    first=round(time.perf_counter()-t,4)
                records.append(msg)
            rc=p.wait()
        wall=round(time.perf_counter()-t,4)
        lines=[m["pos"]["line"] for m in records if m["severity"]=="error"]
        print("DIAGNOSTICS",name,mode,"first",first,"wall",wall,"exit",rc,"errors",lines)
        return rc,first,records,lines
    src.write_text(source)
    rc,first,records,lines=run("stream")
    assert rc==0 and not lines
    before=source.splitlines()
    i=1+max(j for j,l in enumerate(before) if l.startswith("import "))
    before.insert(i,"example : Nat := true")
    before.append("example : Bool := (1 : Nat)")
    src.write_text("\n".join(before)+"\n")
    expected=None
    for mode in ["legacy","stream","stream","legacy"]:
        rc,t,records,lines=run(mode)
        assert rc==1 and lines==[i+1,len(before)],(rc,lines)
        if expected is None:
            expected=records
        assert records==expected,records
    print("IDENTICAL",name,len(expected))
