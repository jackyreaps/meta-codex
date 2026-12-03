import Lean
import Core.ConeAudit

/-!
# FieldProjection: Structure Field Opening & Passive Transport Audit

Provides `#audit_fields <theoremName> <StructureName>`, walking `<theoremName>`'s
transitive dependency cone to count how many declarations directly project each
field of `<StructureName>` (`Expr.proj` or projection accessor), while reporting
whole-structure eliminators (`rec` / `casesOn` / `recOn`) separately.
-/

namespace MetaCodex.Core

open Lean Elab Command

/-- Collect all non-library transitive constants reachable from `root`. Library constants are
    skipped by the module they come from (`isExternalLibraryConst`, shared with `ConeAudit`), so
    core lemmas outside the `Lean.*`/`Init.*` namespaces (e.g. `Nat.add_comm`, `Exists.intro`)
    are not walked either. -/
def collectActiveCone (env : Environment) (root : Name) : Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut queue : List Name := [root]
  let mut ordered : Array Name := #[]
  while !queue.isEmpty do
    let curr :: rest := queue | break
    queue := rest
    if visited.contains curr then continue
    visited := visited.insert curr
    if isExternalLibraryConst env curr then
      continue
    ordered := ordered.push curr
    if let some cinfo := env.find? curr then
      let deps := cinfo.type.getUsedConstants.toList ++
        (match cinfo.value? (allowOpaque := true) with | some v => v.getUsedConstants.toList | none => [])
      queue := queue ++ deps.eraseDups
  return ordered

private partial def scanExprForStruct (structName : Name) (recNames : List Name)
    (projConstMap : Std.HashMap Name Nat) :
    Expr → StateM (ExprSet × Std.HashSet Nat × Bool) Unit
  | e => do
    let (seen, openedIdx, usedRec) ← get
    if seen.contains e then return
    set (seen.insert e, openedIdx, usedRec)
    match e with
    | .proj sName idx inner =>
      if sName == structName then
        let (s, o, r) ← get
        set (s, o.insert idx, r)
      scanExprForStruct structName recNames projConstMap inner
    | .const cName _ =>
      if recNames.contains cName then
        let (s, o, _) ← get
        set (s, o, true)
      else if let some idx := projConstMap[cName]? then
        let (s, o, r) ← get
        set (s, o.insert idx, r)
    | .app fn arg =>
      scanExprForStruct structName recNames projConstMap fn
      scanExprForStruct structName recNames projConstMap arg

    | .lam _ ty body _ | .forallE _ ty body _ =>
      scanExprForStruct structName recNames projConstMap ty
      scanExprForStruct structName recNames projConstMap body
    | .letE _ ty val body _ =>
      scanExprForStruct structName recNames projConstMap ty
      scanExprForStruct structName recNames projConstMap val
      scanExprForStruct structName recNames projConstMap body
    | .mdata _ inner =>
      scanExprForStruct structName recNames projConstMap inner
    | _ => pure ()

/-- `#audit_fields <theoremName> <StructureName>` reports for each field of `<StructureName>`
    how many declarations in `<theoremName>`'s active cone directly project it (`Expr.proj` or
    accessor), plus a separate count of declarations invoking `rec` / `casesOn` / `recOn`. -/
elab "#audit_fields " thmId:ident structId:ident : command => do
  let thmName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thmId
  let structName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo structId
  let env ← getEnv
  let some sinfo := getStructureInfo? env structName
    | throwError "'{structName}' is not a Lean 4 structure."
  let mut projConstMap : Std.HashMap Name Nat := {}
  for i in [:sinfo.fieldNames.size] do
    projConstMap := projConstMap.insert (structName ++ sinfo.fieldNames[i]!) i
  let recNames := [structName ++ `rec, structName ++ `casesOn, structName ++ `recOn]
  let cone := collectActiveCone env thmName

  let mut fieldDeclCounts : Array Nat := Array.replicate sinfo.fieldNames.size 0
  let mut recDeclCount : Nat := 0

  for c in cone do
    if let some cinfo := env.find? c then
      let (_, (_, localOpened, localRec)) := (do
        scanExprForStruct structName recNames projConstMap cinfo.type
        if let some v := cinfo.value? (allowOpaque := true) then
          scanExprForStruct structName recNames projConstMap v).run ({}, {}, false)
      if localRec then
        recDeclCount := recDeclCount + 1
      for idx in localOpened do
        if idx < fieldDeclCounts.size then
          fieldDeclCounts := fieldDeclCounts.set! idx (fieldDeclCounts[idx]! + 1)

  logInfo m!"=== Field Projection Audit: `{thmName}` on `{structName}` ({cone.size} active declarations) ==="
  logInfo m!"  [ELIMINATORS] `{structName}.rec` / `casesOn` / `recOn`: {recDeclCount} declaration(s)"
  for i in [:sinfo.fieldNames.size] do
    let fname := sinfo.fieldNames[i]!
    let cnt := fieldDeclCounts[i]!
    if cnt > 0 then
      logInfo m!"  [OPENED]   {structName}.{fname} — {cnt} declaration(s)"
    else
      logWarning m!"  [UNOPENED] {structName}.{fname} — 0 declarations (carried in cone but never directly projected)"

end MetaCodex.Core
