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
