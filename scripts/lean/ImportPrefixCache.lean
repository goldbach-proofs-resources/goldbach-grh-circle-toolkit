/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich

Copyright (c) 2023 Lean FRO. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Lean 4.36.0's Elab/Frontend.lean and Language/Lean.lean
at commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
The ordered import-prefix cache and single-process batch orchestration are additions.
-/
import Lean.Elab.Frontend

open Lean Lean.Elab Lean.Language

private abbrev PrefixCache := Std.HashMap (Array Import) ImportState

private def loadPrefixes (imports : Array Import) (cache : PrefixCache) :
    IO (ImportState × PrefixCache × Nat) := do
  let mut cache := cache
  let mut ordered := #[]
  let mut state : ImportState := default
  let mut hits := 0
  for imp in imports do
    ordered := ordered.push imp
    if let some saved := cache[ordered]? then
      state := saved
      hits := hits + 1
    else
      let (_, next) ← (importModulesCore (globalLevel := .private) #[imp]).run state
      state := next
      cache := cache.insert ordered state
  return (state, cache, hits)

private partial def collectLints (snap : SnapshotTree) (stx : Option Syntax)
    (acc : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
  snap.children.foldl (init := acc.push (stx, snap.element.diagnostics.msgLog))
    fun entries child => collectLints child.get (child.stx? <|> stx) entries

private partial def lastCommand (snap : Language.Lean.CommandParsedSnapshot) : Command.State :=
  if let some next := snap.nextCmdSnap? then lastCommand next.get
  else snap.elabSnap.resultSnap.get.cmdState

private partial def foldCommands (snap : Language.Lean.CommandParsedSnapshot) (acc : α)
    (f : α → Language.Lean.CommandParsedSnapshot → α) : α :=
  let acc := f acc snap
  if let some next := snap.nextCmdSnap? then foldCommands next.get acc f else acc

private def writeCommands (ctx : Parser.InputContext) (ps : Parser.ModuleParserState)
    (cmd : Command.State) (opts : Options) (output : System.FilePath) : IO Bool := do
  let first := (← Language.Lean.processCommands ctx ps cmd none).get
  let tree := Language.toSnapshotTree first
  if ← tree.runAndReport opts false {} then return false
  let last := lastCommand first
  let entries := foldCommands first #[] (· ++ ·.elabSnap.resultSnap.get.codeQualityEntryTasks)
  let mut env := last.env
  for task in entries do
    env := Lean.Linter.codeQualityLogExt.modifyState env (· ++ task.get)
  env ← Linter.recordLints ctx.fileMap env (collectLints tree none #[])
  if let some dir := output.parent then IO.FS.createDirAll dir
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get last.scopes[0]!.opts) env output
  return true

private def cacheFirstImport (m : Name) (output : System.FilePath) (imports : Array Import)
    (loaded : ImportState) (cache : PrefixCache) : IO PrefixCache := do
  -- In a legacy file the ordinary first explicit import visits its dependencies
  -- with exactly the traversal flags used when it was a root. Check its actual
  -- serialized header and search-path resolution before reusing that state.
  let initPrefix : Array Import := #[{module := `Init}, {module := `Init, isMeta := true}]
  if imports.extract 0 2 != initPrefix then return cache
  let (data, _) ← readModuleData output
  if data.isModule || data.imports != imports then
    throw (IO.userError s!"unexpected serialized import header for {m}")
  let resolved ← IO.FS.realPath (← findOLean m)
  if resolved != (← IO.FS.realPath output) then
    throw (IO.userError s!"a different artifact shadows {m}")
  let (_, complete) ← (importModulesCore (globalLevel := .private) #[{module := m}]).run loaded
  return cache.insert (initPrefix.push {module := m}) complete

private def reportMessages (messages : MessageLog) : IO Unit := do
  for msg in messages.toList do IO.eprintln (← msg.toString)

unsafe def main (args : List String) : IO UInt32 := do
  let outputRoot :: modules := args | throw (IO.userError "expected an output root and module names")
  initSearchPath (← findSysroot)
  let opts := Elab.async.set (Lean.internal.cmdlineSnapshots.set {} true) true
  let mut cache : PrefixCache := {}
  let mut lastHeader? : Option (Array Import × Environment) := none
  let mut pending : NameSet := modules.foldl (fun s m => s.insert m.toName) {}
  for moduleName in modules do
    let start ← IO.monoMsNow
    if (moduleName.splitOn ".").any String.isEmpty ||
        moduleName.any (fun c => c == '/' || c == '\\' || c == ':') then
      throw (IO.userError "expected a dotted module name")
    let m := moduleName.toName
    let rel : System.FilePath := moduleName.replace "." "/"
    let file := (rel.addExtension "lean").toString
    let output := (System.FilePath.mk outputRoot / rel).addExtension "olean"
    if ← output.pathExists then throw (IO.userError s!"output already exists for {m}")
    let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
    let (stx, ps, messages) ← Parser.parseHeader ctx
    let header : Elab.HeaderSyntax := stx
    if messages.hasErrors then
      reportMessages messages
      return 1
    if header.isModule then throw (IO.userError s!"{m} uses the unsupported module header")
    let imports := header.imports
    if let some later := imports.find? (fun imp => pending.contains imp.module) then
      throw (IO.userError s!"{m} imports {later.module} before it has been built")
    -- As in the stock frontend, imported extensions must run their initializers.
    enableInitializersExecution
    let (imported, loaded, updated, hits) ← withImporting do
      let (loaded, updated, hits) ← loadPrefixes imports cache
      let imported ← match lastHeader? with
        | some (old, env) =>
          if old == imports then pure env else finalizeImport loaded imports opts 0 false true .private
        | none => finalizeImport loaded imports opts 0 false true .private
      return (imported, loaded, updated, hits)
    lastHeader? := some (imports, imported)
    let importMs := (← IO.monoMsNow) - start
    let env := (imported.setMainModule m).setModulePackage none
    let messages := checkDeprecatedImports env imports opts ctx header.startPos messages
      (headerStx? := header) (origHeaderStx? := header)
    let messages := checkModuleNamePortability m ctx header.startPos messages
    reportMessages messages
    if messages.hasErrors then return 1
    let fileOpts ← Language.Lean.reparseOptions opts
    let cmd := Command.mkState env messages fileOpts
    unless ← writeCommands ctx ps cmd fileOpts output do return 1
    cache ← cacheFirstImport m output imports loaded updated
    pending := pending.erase m
    IO.println s!"{m}: {hits}/{imports.size} prefix hits, import {importMs} ms, total {(← IO.monoMsNow) - start} ms"
    (← IO.getStdout).flush
  return 0
