#!/usr/bin/env python3
"""Opt-in multi-core Lean 4.36.0 kernel replay PRETEST filter (NON-AUTHORITATIVE).

Security & Governance Contract:
  - Strictly PRETEST-ONLY (anti-DDoS / fast rejection filter).
  - NEVER replaces or modifies `verify.py`, `CheckLemma.lean`, `ci_pr_gate.py`,
    or `main_guard.py`.
  - Every JSON verdict is hard-stamped with:
        "authority": "PRETEST_ONLY_NON_AUTHORITATIVE"
        "requires_official_replay": true
  - Stages its temporary Lean harness strictly outside the repository tree inside
    an ephemeral temp directory (or explicit external `--cache-dir`), never leaving
    `.olean` or binary artifacts inside the repo.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

AUTHORITY_LABEL = "PRETEST_ONLY_NON_AUTHORITATIVE"
SCHEMA_VERSION = "goldbach_parallel_pretest_replay.v1"
DEFAULT_MAX_WORKERS = 8

# Clean Frontier-Level Parallel Kernel Replay v2.1 Lean harness (staged externally only).
LEAN_HARNESS_SOURCE = r'''import Lean
open Lean

namespace ParallelPretestReplay

@[extern "lean_environment_add"]
private unsafe opaque addCertified (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment

private def addDeclCoreIO (env : Kernel.Environment) (ctx : String) (d : Declaration) : IO Kernel.Environment := do
  match env.addDeclCore 0 0 d (cancelTk? := none) with
  | .ok env' => return env'
  | .error ex => throw <| .userError s!"{ctx}: {← ex.toMessageData {} |>.toString}"

private def isDuplicateThm (env : Kernel.Environment) (info : TheoremVal) : Bool :=
  match env.find? info.name with
  | some (.thmInfo info') =>
    info.name == info'.name &&
    info.type == info'.type &&
    info.levelParams == info'.levelParams &&
    info.all == info'.all
  | _ => false

private def quotNames : Array Name := #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

private inductive UnitId where
  | decl (rep : Name)
  | quotInit
  deriving BEq, Hashable, Inhabited

private def UnitId.lt : UnitId → UnitId → Bool
  | .quotInit, .quotInit => false
  | .quotInit, .decl _ => true
  | .decl _, .quotInit => false
  | .decl a, .decl b => Name.quickLt a b

private def UnitId.toStr : UnitId → String
  | .quotInit => "<quotInit>"
  | .decl n => n.toString

unsafe def parallelReplay (base : Kernel.Environment) (newConstants : Std.HashMap Name ConstantInfo)
    (numWorkers : Nat := 4) : IO Kernel.Environment := do
  let workers := max 1 numWorkers

  let mut active : Std.HashMap Name ConstantInfo := {}
  let mut postponedCtors : Array Name := #[]
  let mut postponedRecs : Array Name := #[]
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      active := active.insert n ci
      match ci with
      | .ctorInfo _ => postponedCtors := postponedCtors.push n
      | .recInfo _  => postponedRecs := postponedRecs.push n
      | _ => pure ()

  let sortedActive := active.toList.map (·.1) |>.toArray |>.qsort Name.quickLt

  let mut ownerOf : Std.HashMap Name UnitId := {}
  let mut unitMembers : Std.HashMap UnitId (Array Name) := {}
  let mut hasQuot := false

  for n in sortedActive do
    let some ci := active[n]? | continue
    match ci with
    | .inductInfo info =>
      let rep := info.all.headD n
      let uid := UnitId.decl rep
      if !unitMembers.contains uid then
        let mut members : Array Name := #[]
        for m in info.all do
          ownerOf := ownerOf.insert m uid
          members := members.push m
          if let some (.inductInfo mci) := active[m]? then
            for cn in mci.ctors do
              ownerOf := ownerOf.insert cn uid
        unitMembers := unitMembers.insert uid members
    | .quotInfo _ =>
      hasQuot := true
      for qn in quotNames do
        ownerOf := ownerOf.insert qn .quotInit
    | .ctorInfo _ | .recInfo _ => pure ()
    | .thmInfo info =>
      if !isDuplicateThm base info then
        let uid := UnitId.decl n
        ownerOf := ownerOf.insert n uid
        unitMembers := unitMembers.insert uid #[n]
    | _ =>
      let uid := UnitId.decl n
      ownerOf := ownerOf.insert n uid
      unitMembers := unitMembers.insert uid #[n]

  for n in postponedCtors do
    if !ownerOf.contains n then
      if let some (.ctorInfo info) := active[n]? then
        if let some (.inductInfo ici) := active[info.induct]? then
          ownerOf := ownerOf.insert n (.decl (ici.all.headD info.induct))

  for n in postponedRecs do
    if let some (.recInfo info) := active[n]? then
      let rep := info.all.headD n
      if let some uid := ownerOf[rep]? then
        ownerOf := ownerOf.insert n uid

  if hasQuot then
    unitMembers := unitMembers.insert .quotInit #[]

  let mut unitDeps : Std.HashMap UnitId (Array UnitId) := {}
  let sortedUnits := unitMembers.toList.map (·.1) |>.toArray |>.qsort UnitId.lt

  for u in sortedUnits do
    let mut depSet : Std.HashSet UnitId := {}
    let isInductUnit := match u with
      | .decl rep => match active[rep]? with | some (.inductInfo _) => true | _ => false
      | .quotInit => false

    let addDep := fun (d : Name) (acc : Std.HashSet UnitId) =>
      match ownerOf[d]? with
      | some du => if isInductUnit && du == u then acc else acc.insert du
      | none => acc

    match u with
    | .quotInit =>
      depSet := addDep `Eq depSet
    | .decl _ =>
      for m in unitMembers[u]! do
        if let some ci := active[m]? then
          for d in ci.getUsedConstantsAsSet do
            depSet := addDep d depSet
          if let .inductInfo ici := ci then
            for cn in ici.ctors do
              if let some cci := active[cn]? then
                for d in cci.getUsedConstantsAsSet do
                  depSet := addDep d depSet
      if isInductUnit then
        for rn in postponedRecs do
          if ownerOf[rn]? == some u then
            if let some rci := active[rn]? then
              for d in rci.getUsedConstantsAsSet do
                depSet := addDep d depSet

    unitDeps := unitDeps.insert u (depSet.toArray)

  let mut env := base
  let mut doneUnits : Std.HashSet UnitId := {}
  let mut remaining := sortedUnits

  while !remaining.isEmpty do
    let mut readyNonThms : Array UnitId := #[]
    let mut readyThms : Array TheoremVal := #[]
    let mut nextRemaining : Array UnitId := #[]

    for u in remaining do
      let deps := unitDeps.getD u #[]
      if !deps.all (doneUnits.contains ·) then
        nextRemaining := nextRemaining.push u
      else
        match u with
        | .quotInit => readyNonThms := readyNonThms.push u
        | .decl rep =>
          match active[rep]? with
          | some (.thmInfo info) =>
            if isDuplicateThm env info then
              doneUnits := doneUnits.insert u
            else
              readyThms := readyThms.push info
          | _ => readyNonThms := readyNonThms.push u

    if readyNonThms.isEmpty && readyThms.isEmpty && nextRemaining.size == remaining.size then
      throw <| .userError s!"CYCLE_DETECTED: remaining {remaining.size} unit(s), first='{remaining[0]!.toStr}'"

    for u in readyNonThms do
      match u with
      | .quotInit =>
        if !env.quotInit then
          env ← addDeclCoreIO env "quot" .quotDecl
      | .decl rep =>
        match active[rep]! with
        | .defnInfo info   => env ← addDeclCoreIO env s!"defn '{rep}'" (.defnDecl info)
        | .axiomInfo info  => env ← addDeclCoreIO env s!"axiom '{rep}'" (.axiomDecl info)
        | .opaqueInfo info => env ← addDeclCoreIO env s!"opaque '{rep}'" (.opaqueDecl info)
        | .inductInfo info =>
          let all ← info.all.mapM fun m => do
            let some c := active[m]? | throw <| .userError s!"missing mutual inductive '{m}'"
            pure c
          let types : List InductiveType ← all.mapM fun gci => do
            let ctors ← gci.inductiveVal!.ctors.mapM fun cn => do
              let some c := active[cn]? | throw <| .userError s!"missing ctor '{cn}'"
              pure { name := c.name, type := c.type }
            pure { name := gci.name, type := gci.type, ctors := ctors }
          env ← addDeclCoreIO env s!"induct '{rep}'" (.inductDecl info.levelParams info.numParams types false)
        | _ => pure ()
      doneUnits := doneUnits.insert u

    let total := readyThms.size
    if total > 0 then
      let wCount := min workers total
      let mut buckets : Array (Array TheoremVal) := Array.replicate wCount #[]
      for idx in [:total] do
        let b := idx % wCount
        buckets := buckets.set! b (buckets[b]!.push readyThms[idx]!)

      let snapEnv := env
      let mut tasks : Array (Task (Except IO.Error (Option (Name × String)))) := #[]
      for bucket in buckets do
        let t ← IO.asTask (prio := .dedicated) do
          for info in bucket do
            match snapEnv.addDeclCore 0 0 (.thmDecl info) (cancelTk? := none) with
            | .ok _ => pure ()
            | .error ex =>
              let msg ← ex.toMessageData {} |>.toString
              return some (info.name, msg)
          return none
        tasks := tasks.push t

      let mut firstErrs : Array (Name × String) := #[]
      let mut ioErr? : Option IO.Error := none
      for t in tasks do
        match ← IO.wait t with
        | .error e => if ioErr?.isNone then ioErr? := some e
        | .ok (some err) => firstErrs := firstErrs.push err
        | .ok none => pure ()

      if let some e := ioErr? then throw e
      if !firstErrs.isEmpty then
        let sortedErrs := firstErrs.qsort (fun a b => Name.quickLt a.1 b.1)
        let (nm, msg) := sortedErrs[0]!
        throw <| .userError s!"KERNEL_REJECTED '{nm}': {msg}"

      for info in readyThms do
        env := addCertified env (.thmInfo info)
        doneUnits := doneUnits.insert (.decl info.name)

    remaining := nextRemaining

  for ctor in postponedCtors do
    match env.find? ctor, active[ctor]? with
    | some (.ctorInfo a), some (.ctorInfo b) =>
      if !(a == b) then throw <| .userError s!"INVALID_CONSTRUCTOR: '{ctor}'"
    | _, _ => throw <| .userError s!"MISSING_CONSTRUCTOR: '{ctor}'"

  for recName in postponedRecs do
    match env.find? recName, active[recName]? with
    | some (.recInfo a), some (.recInfo b) =>
      if !(a == b) then throw <| .userError s!"INVALID_RECURSOR: '{recName}'"
    | _, _ => throw <| .userError s!"MISSING_RECURSOR: '{recName}'"

  return env

private def verifyExactEnvMatch (base official parallel : Kernel.Environment) : IO Nat := do
  if official.quotInit != parallel.quotInit then
    throw <| .userError s!"DIFF_FAIL: quotInit mismatch"
  let offDelta := official.constants.foldStage2 (fun acc n c =>
    if (base.find? n).isSome then acc else acc.insert n c) ({} : Std.HashMap Name ConstantInfo)
  let parDelta := parallel.constants.foldStage2 (fun acc n c =>
    if (base.find? n).isSome then acc else acc.insert n c) ({} : Std.HashMap Name ConstantInfo)
  if offDelta.size != parDelta.size then
    throw <| .userError s!"DIFF_FAIL: delta size mismatch ({offDelta.size} vs {parDelta.size})"
  for (n, cOff) in offDelta.toList do
    let some cPar := parDelta[n]? | throw <| .userError s!"DIFF_FAIL: missing '{n}'"
    if cOff.name != cPar.name || cOff.levelParams != cPar.levelParams || cOff.type != cPar.type then
      throw <| .userError s!"DIFF_FAIL: header mismatch on '{n}'"
    match cOff, cPar with
    | .thmInfo a, .thmInfo b =>
      if a.value != b.value || a.all != b.all then throw <| .userError s!"DIFF_FAIL: thm mismatch on '{n}'"
    | .defnInfo a, .defnInfo b =>
      if a.value != b.value || a.hints != b.hints || a.safety != b.safety then
        throw <| .userError s!"DIFF_FAIL: defn mismatch on '{n}'"
    | .axiomInfo a, .axiomInfo b =>
      if a.isUnsafe != b.isUnsafe then throw <| .userError s!"DIFF_FAIL: axiom mismatch on '{n}'"
    | .opaqueInfo a, .opaqueInfo b =>
      if a.value != b.value || a.isUnsafe != b.isUnsafe then throw <| .userError s!"DIFF_FAIL: opaque mismatch on '{n}'"
    | .inductInfo a, .inductInfo b =>
      if a.ctors != b.ctors || a.all != b.all then throw <| .userError s!"DIFF_FAIL: induct mismatch on '{n}'"
    | .ctorInfo a, .ctorInfo b =>
      if !(a == b) then throw <| .userError s!"DIFF_FAIL: ctor mismatch on '{n}'"
    | .recInfo a, .recInfo b =>
      if !(a == b) then throw <| .userError s!"DIFF_FAIL: rec mismatch on '{n}'"
    | .quotInfo a, .quotInfo b =>
      if a.kind != b.kind then throw <| .userError s!"DIFF_FAIL: quot mismatch on '{n}'"
    | _, _ => throw <| .userError s!"DIFF_FAIL: kind mismatch on '{n}'"
  return offDelta.size

unsafe def runCheck (modStr : String) (workers : Nat) (diffOfficial : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let modName := modStr.toName
  let fullEnv ← importModules #[{ module := modName }] {} (trustLevel := 0) (loadExts := false)
  let some modIdx := fullEnv.getModuleIdx? modName
    | throw <| .userError s!"module '{modName}' not found"
  let modData := fullEnv.header.moduleData[modIdx.toNat]!
  let baseImports := modData.imports.map fun imp => { module := imp.module : Import }
  let baseEnv ← importModules baseImports {} (trustLevel := 0) (loadExts := false)
  let base := baseEnv.toKernelEnv

  let mut modConsts : Std.HashMap Name ConstantInfo := {}
  let mut thmCount := 0
  for i in [:modData.constNames.size] do
    let n := modData.constNames[i]!
    let c := modData.constants[i]!
    modConsts := modConsts.insert n c
    if c matches .thmInfo _ then thmCount := thmCount + 1

  let t0 ← IO.monoMsNow
  let parEnv ← parallelReplay base modConsts workers
  let parMs := (← IO.monoMsNow) - t0
  IO.println s!"PRETEST_PAR_OK module={modName} constants={modConsts.size} theorems={thmCount} workers={workers} parallel_ms={parMs}"

  if diffOfficial then
    let t1 ← IO.monoMsNow
    let offEnv ← base.replay modConsts
    let offMs := (← IO.monoMsNow) - t1
    let matched ← verifyExactEnvMatch base offEnv parEnv
    IO.println s!"PRETEST_DIFF_OK matched_constants={matched} official_ms={offMs}"

  return 0

end ParallelPretestReplay

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [modStr, wStr, diffFlag] =>
    let w := wStr.toNat?.getD 4
    let diff := diffFlag == "1"
    ParallelPretestReplay.runCheck modStr w diff
  | _ =>
    IO.eprintln "usage: parallel_pretest_harness <module> <workers> <diff:0|1>"
    return 2
'''


def clamp_workers(workers: int, max_workers: int = DEFAULT_MAX_WORKERS) -> int:
    if max_workers < 1:
        raise ValueError("max_workers must be >= 1")
    return max(1, min(int(workers), int(max_workers)))


def harness_sha256() -> str:
    return hashlib.sha256(LEAN_HARNESS_SOURCE.encode("utf-8")).hexdigest()


def render_lean_harness() -> str:
    return LEAN_HARNESS_SOURCE


def parse_harness_output(stdout: str) -> dict[str, object]:
    out: dict[str, object] = {}
    m_par = re.search(
        r"^PRETEST_PAR_OK\s+module=(\S+)\s+constants=(\d+)\s+theorems=(\d+)\s+workers=(\d+)\s+parallel_ms=(\d+)\s*$",
        stdout,
        re.M,
    )
    if m_par:
        out["module"] = m_par.group(1)
        out["constants"] = int(m_par.group(2))
        out["theorems"] = int(m_par.group(3))
        out["workers"] = int(m_par.group(4))
        out["parallel_ms"] = int(m_par.group(5))
    m_diff = re.search(
        r"^PRETEST_DIFF_OK\s+matched_constants=(\d+)\s+official_ms=(\d+)\s*$",
        stdout,
        re.M,
    )
    if m_diff:
        out["matched_constants"] = int(m_diff.group(1))
        out["official_ms"] = int(m_diff.group(2))
    return out


def build_pretest_verdict(
    *,
    module: str,
    workers: int,
    status: str,
    returncode: int | None,
    elapsed_ms: int,
    parsed: dict[str, object] | None = None,
    error: str | None = None,
) -> dict[str, object]:
    """Build a strictly non-authoritative pretest verdict envelope."""
    verdict: dict[str, object] = {
        "schema_version": SCHEMA_VERSION,
        "authority": AUTHORITY_LABEL,
        "requires_official_replay": True,
        "harness_sha256": harness_sha256(),
        "module": module,
        "workers": workers,
        "status": status,
        "returncode": returncode,
        "elapsed_ms": elapsed_ms,
    }
    if parsed:
        verdict.update(parsed)
    if error:
        verdict["error"] = error
    return verdict


def _validate_cache_dir(cache_dir: Path, project_dir: Path, repo_root: Path | None = None) -> Path:
    c = cache_dir.resolve()
    p = project_dir.resolve()
    r = (repo_root or Path(__file__).resolve().parents[1]).resolve()
    if c.is_relative_to(r) or r.is_relative_to(c):
        raise ValueError(f"--cache-dir must stay strictly outside the toolkit repository: {c}")
    if c.is_relative_to(p) or p.is_relative_to(c):
        raise ValueError(f"--cache-dir must not overlap --project: {c}")
    if c.exists():
        if (c / ".git").exists() or (c / "lakefile.lean").exists():
            raise ValueError(f"--cache-dir points to an existing git/Lake directory: {c}")
        toml = c / "lakefile.toml"
        if toml.exists() and 'name = "pretest_harness_pkg"' not in toml.read_text(encoding="utf-8", errors="replace"):
            raise ValueError(f"--cache-dir contains an unrelated lakefile.toml: {c}")
    return c


def _write_stdout_utf8(text: str) -> None:
    if hasattr(sys.stdout, "reconfigure"):
        try:
            sys.stdout.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass
    try:
        sys.stdout.write(text)
    except UnicodeEncodeError:
        if hasattr(sys.stdout, "buffer"):
            sys.stdout.buffer.write(text.encode("utf-8", errors="replace"))
        else:
            sys.stdout.write(text.encode("ascii", errors="replace").decode("ascii"))


def _ensure_harness_binary(cache_dir: Path, toolchain: str, lake_bin: str, timeout_s: int | None = None) -> Path:
    cache_dir.mkdir(parents=True, exist_ok=True)
    exe_name = "pretest_harness.exe" if os.name == "nt" else "pretest_harness"
    exe_path = cache_dir / ".lake" / "build" / "bin" / exe_name
    stamp_path = cache_dir / ".harness.sha256"
    want_sha = harness_sha256()

    if exe_path.is_file() and stamp_path.is_file() and stamp_path.read_text(encoding="utf-8").strip() == want_sha:
        return exe_path

    (cache_dir / "lean-toolchain").write_text(toolchain.strip() + "\n", encoding="utf-8", newline="\n")
    (cache_dir / "lakefile.toml").write_text(
        'name = "pretest_harness_pkg"\n\n'
        '[[lean_exe]]\n'
        'name = "pretest_harness"\n'
        'root = "ParallelPretestReplay"\n'
        'supportInterpreter = true\n',
        encoding="utf-8",
        newline="\n",
    )
    (cache_dir / "ParallelPretestReplay.lean").write_text(LEAN_HARNESS_SOURCE, encoding="utf-8", newline="\n")
    res = subprocess.run(
        [lake_bin, "build", "pretest_harness"],
        cwd=cache_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout_s,
    )
    if res.returncode != 0 or not exe_path.is_file():
        raise RuntimeError(f"Failed to build pretest harness (exit={res.returncode}): {res.stderr or res.stdout}")
    stamp_path.write_text(want_sha + "\n", encoding="utf-8", newline="\n")
    return exe_path


def run_pretest_check(
    *,
    project_dir: Path,
    module: str,
    workers: int,
    max_workers: int,
    timeout_s: int,
    diff_official: bool,
    lake_bin: str,
    cache_dir: Path | None,
) -> dict[str, object]:
    tc_path = project_dir / "lean-toolchain"
    if not tc_path.is_file():
        raise FileNotFoundError(f"lean-toolchain not found in {project_dir}")
    toolchain = tc_path.read_text(encoding="utf-8").strip()
    eff_workers = clamp_workers(workers, max_workers)

    def _run_with_dir(hdir: Path) -> dict[str, object]:
        t0 = time.perf_counter()
        deadline = time.monotonic() + max(1, timeout_s)
        try:
            build_budget = max(1, int(deadline - time.monotonic()))
            exe_path = _ensure_harness_binary(hdir, toolchain, lake_bin, timeout_s=build_budget)
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise subprocess.TimeoutExpired(cmd=[lake_bin, "build", "pretest_harness"], timeout=timeout_s)
            cmd = [lake_bin, "env", str(exe_path), module, str(eff_workers), "1" if diff_official else "0"]
            proc = subprocess.run(
                cmd,
                cwd=project_dir,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=max(1, int(remaining)),
            )
        except subprocess.TimeoutExpired:
            elapsed = int(round((time.perf_counter() - t0) * 1000))
            return build_pretest_verdict(
                module=module,
                workers=eff_workers,
                status="PRETEST_TIMEOUT",
                returncode=None,
                elapsed_ms=elapsed,
                error=f"Pretest exceeded {timeout_s}s timeout",
            )
        elapsed = int(round((time.perf_counter() - t0) * 1000))
        parsed = parse_harness_output(proc.stdout or "")
        if proc.returncode == 0 and "parallel_ms" in parsed:
            return build_pretest_verdict(
                module=module,
                workers=eff_workers,
                status="PRETEST_PASS",
                returncode=0,
                elapsed_ms=elapsed,
                parsed=parsed,
            )
        err_text = ((proc.stderr or "") + "\n" + (proc.stdout or "")).strip()
        return build_pretest_verdict(
            module=module,
            workers=eff_workers,
            status="PRETEST_REJECT",
            returncode=proc.returncode,
            elapsed_ms=elapsed,
            parsed=parsed,
            error=err_text[-800:] if err_text else "pretest harness failed",
        )

    if cache_dir is not None:
        return _run_with_dir(_validate_cache_dir(cache_dir, project_dir))
    with tempfile.TemporaryDirectory(prefix="goldbach_parallel_pretest_") as td:
        return _run_with_dir(Path(td))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Opt-in multi-core Lean 4.36.0 kernel replay PRETEST filter "
            "(PRETEST_ONLY_NON_AUTHORITATIVE; never replaces official single-threaded replay)."
        )
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_chk = sub.add_parser("check", help="Run non-authoritative parallel pretest replay on a compiled Lean module")
    p_chk.add_argument("--project", type=Path, required=True, help="Pinned Lean 4.36.0 project dir (e.g. goldbach-proofs/lean)")
    p_chk.add_argument("--module", required=True, help="Compiled Lean module name (e.g. Mathlib.Algebra.Polynomial.Basic)")
    p_chk.add_argument("--workers", type=int, default=4, help="Requested worker count (clamped to --max-workers)")
    p_chk.add_argument("--max-workers", type=int, default=DEFAULT_MAX_WORKERS, help="Hard worker cap for DoS protection")
    p_chk.add_argument("--timeout", type=int, default=180, help="Wall-clock timeout in seconds")
    p_chk.add_argument("--diff-official", action="store_true", help="Also run official base.replay and assert 100% stage-2 diff")
    p_chk.add_argument("--lake", default="lake", help="Path to lake executable")
    p_chk.add_argument("--cache-dir", type=Path, default=None, help="Optional external directory outside repo to cache harness binary")
    p_chk.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON pretest verdict")

    p_hash = sub.add_parser("harness-info", help="Print pretest harness SHA-256 and non-authoritative policy")
    p_hash.add_argument("--print-source", action="store_true", help="Print embedded Lean harness source")

    args = ap.parse_args(argv)
    if args.cmd == "harness-info":
        if args.print_source:
            _write_stdout_utf8(render_lean_harness())
        else:
            _write_stdout_utf8(json.dumps({
                "schema_version": SCHEMA_VERSION,
                "authority": AUTHORITY_LABEL,
                "requires_official_replay": True,
                "harness_sha256": harness_sha256(),
            }, indent=2) + "\n")
        return 0

    verdict = run_pretest_check(
        project_dir=args.project.resolve(),
        module=args.module,
        workers=args.workers,
        max_workers=args.max_workers,
        timeout_s=args.timeout,
        diff_official=args.diff_official,
        lake_bin=args.lake,
        cache_dir=args.cache_dir,
    )
    rendered = json.dumps(verdict, ensure_ascii=False, indent=2)
    if args.json_out is not None:
        args.json_out.resolve().write_text(rendered + "\n", encoding="utf-8", newline="\n")
    _write_stdout_utf8(rendered + "\n")
    return 0 if verdict["status"] == "PRETEST_PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
