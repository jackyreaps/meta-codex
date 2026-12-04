import Lean
import Core.ConeAudit

/-!
# FieldProjection: Structure Field Opening & Passive Transport Audit

Provides `#audit_fields <theoremName> <StructureName>`, walking `<theoremName>`'s
transitive dependency cone to count how many declarations directly project each
field of `<StructureName>` (`Expr.proj` or projection accessor), reporting both
total declarations and named-only declarations (excluding `_proof_N`, `match_N`,
`_private`, etc.) alongside whole-structure eliminators (`rec` / `casesOn` / `recOn`).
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

/-- Returns `true` when `n` is a user-named declaration rather than an auto-generated
    Lean helper (`_private`, `_proof_N`, `match_N`, `_cstage`, `_sunfold`, `_unary`, etc.). -/
private def isUserNamedDecl (n : Name) : Bool :=
  let s := n.toString
  !n.isInternalDetail &&
  !s.startsWith "_private." &&
  (s.splitOn ".").all fun part =>
    !part.startsWith "_proof_" &&
    !part.startsWith "match_" &&
    !part.startsWith "_cstage" &&
    !part.startsWith "_sunfold" &&
    !part.startsWith "_unary" &&
    !part.startsWith "_mutual"

private partial def scanExprForStruct (structName : Name) (recNames : List Name)
    (projConstMap : Std.HashMap Name Nat) :
    Expr → StateM (Std.HashSet UInt64 × Std.HashSet Nat × Bool) Unit
  | e => do
    let h := e.hash
    let (seen, openedIdx, usedRec) ← get
    if seen.contains h then return
    set (seen.insert h, openedIdx, usedRec)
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
    both total and named-only counts of declarations in `<theoremName>`'s active cone that
    directly project it (`Expr.proj` or accessor), plus separate counts for `rec`/`casesOn`. -/
elab "#audit_fields " thmId:ident structId:ident : command => do
  let thmName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thmId
  let structName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo structId
  let env ← getEnv
  let some sinfo := getStructureInfo? env structName
    | throwError m!"'{structName}' is not a Lean 4 structure."
  let mut projConstMap : Std.HashMap Name Nat := {}
  for i in [:sinfo.fieldNames.size] do
    projConstMap := projConstMap.insert (structName ++ sinfo.fieldNames[i]!) i
  let recNames := [structName ++ `rec, structName ++ `casesOn, structName ++ `recOn]
  let cone := collectActiveCone env thmName

  let mut allCounts : Array Nat := Array.replicate sinfo.fieldNames.size 0
  let mut namedCounts : Array Nat := Array.replicate sinfo.fieldNames.size 0
  let mut allRecCount : Nat := 0
  let mut namedRecCount : Nat := 0
  let mut namedConeSize : Nat := 0

  for c in cone do
    let isNamed := isUserNamedDecl c
    if isNamed then
      namedConeSize := namedConeSize + 1
    if let some cinfo := env.find? c then
      let (_, (_, localOpened, localRec)) := (do
        scanExprForStruct structName recNames projConstMap cinfo.type
        if let some v := cinfo.value? (allowOpaque := true) then
          scanExprForStruct structName recNames projConstMap v).run ({}, {}, false)
      if localRec then
        allRecCount := allRecCount + 1
        if isNamed then
          namedRecCount := namedRecCount + 1
      for idx in localOpened do
        if idx < allCounts.size then
          allCounts := allCounts.set! idx (allCounts[idx]! + 1)
          if isNamed then
            namedCounts := namedCounts.set! idx (namedCounts[idx]! + 1)

  logInfo m!"=== Field Projection Audit: `{thmName}` on `{structName}` ({cone.size} total / {namedConeSize} named active declarations) ==="
  logInfo m!"  [ELIMINATORS] `{structName}.rec` / `casesOn` / `recOn`: {allRecCount} total / {namedRecCount} named"
  for i in [:sinfo.fieldNames.size] do
    let fname := sinfo.fieldNames[i]!
    let aCnt := allCounts[i]!
    let nCnt := namedCounts[i]!
    if aCnt > 0 then
      logInfo m!"  [OPENED]   {structName}.{fname} — {aCnt} total / {nCnt} named"
    else
      logWarning m!"  [UNOPENED] {structName}.{fname} — 0 total / 0 named (carried in cone but never directly projected)"

end MetaCodex.Core
