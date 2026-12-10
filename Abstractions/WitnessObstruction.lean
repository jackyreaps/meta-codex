import Lean

/-!
# WitnessObstruction: Bundled Parameter Witnesses, Wrapper Towers, and `#audit_witness`

Formalizes and audits bundled spectral/structural parameter witnesses (`LayeredWitness`,
`NestedWitnessTower`, and withheld definitions) where uninstantiated structures smuggle
unproved `Prop` obligations behind decorative parameters.

Provides `#audit_witness T` to inspect binder structures of `T` for:
1. Global environment inhabitation (`[INHABITED]` vs. `[UNINHABITED WITNESS]`), and
2. Recursively flattened `Prop`-valued obligation fields (`[SMUGGLED PROP FIELD]`).
-/

namespace MetaCodex.Abstractions

/-- An abstract parameter bundle claiming `TargetProp` via a decorative spectral/structural
    premise gated onto an unproved bottleneck obligation `Bottleneck`. -/
structure LayeredWitness (Bottleneck : Prop) where
  decorativePremise : Prop
  bottleneckGate : decorativePremise → Bottleneck
  hasPremise : decorativePremise

/-- **Conditional Shell Soundness:**
    `LayeredWitness Bottleneck → TargetProp` is kernel-valid whenever `Bottleneck → TargetProp`,
    independent of whether `Bottleneck` is inhabited or true. -/
theorem conditional_shell_sound {Bottleneck TargetProp : Prop}
    (h_step : Bottleneck → TargetProp) (w : LayeredWitness Bottleneck) : TargetProp :=
  h_step (w.bottleneckGate w.hasPremise)

/-- **Explosion From a Refuted Bottleneck:**
    When `¬ Bottleneck`, `LayeredWitness Bottleneck` implies any `AnyProp` (including `False`). -/
theorem vacuous_shell_proves_anything_when_refuted {Bottleneck AnyProp : Prop}
    (hFalse : ¬ Bottleneck) (w : LayeredWitness Bottleneck) : AnyProp :=
  False.elim (hFalse (w.bottleneckGate w.hasPremise))

/-- **Witness Inhabitation Equivalence:**
    Inhabiting a bundled witness structure is logically equivalent to proving `Bottleneck`
    directly; decorative spectral or group-theoretic premises add zero constructive leverage. -/
theorem witness_inhabitation_iff_bottleneck {Bottleneck : Prop}
    (h_dec : Prop) (hp : h_dec) :
    Nonempty (LayeredWitness Bottleneck) ↔ Bottleneck := by
  constructor
  · rintro ⟨w⟩
    exact w.bottleneckGate w.hasPremise
  · intro hb
    exact ⟨{ decorativePremise := h_dec, bottleneckGate := fun _ => hb, hasPremise := hp }⟩

/-- **Uninhabited Witness Obstruction:**
    If `¬ Bottleneck`, `LayeredWitness Bottleneck` admits no global inhabitant. -/
theorem refuted_bottleneck_forces_uninhabited_witness {Bottleneck : Prop}
    (hFalse : ¬ Bottleneck) :
    LayeredWitness Bottleneck → False :=
  fun w => hFalse (w.bottleneckGate w.hasPremise)

/-- Inductive `n`-layer wrapper tower stacking `n` decorative `LayeredWitness` shells
    around a single leaf obligation `Bottleneck` (living in `Type`). -/
def NestedWitnessTower : Nat → Prop → Type
  | 0, Bottleneck => PLift Bottleneck
  | n + 1, Bottleneck => LayeredWitness (Nonempty (NestedWitnessTower n Bottleneck))

/-- **Multi-Layer Tower Collapse:**
    At any stacking depth `n`, inhabiting an `n`-layer nested parameter witness reduces
    inductively to proving the single leaf `Bottleneck`. -/
theorem nested_tower_collapses_to_leaf (n : Nat) {Bottleneck : Prop}
    (h_dec : Prop) (hp : h_dec) :
    Nonempty (NestedWitnessTower n Bottleneck) ↔ Bottleneck := by
  induction n with
  | zero =>
    exact ⟨fun ⟨⟨hb⟩⟩ => hb, fun hb => ⟨⟨hb⟩⟩⟩
  | succ k ih =>
    dsimp [NestedWitnessTower]
    exact Iff.trans (witness_inhabitation_iff_bottleneck h_dec hp) ih

/-- **Withheld-Definition Smuggling Tautology:**
    Any existential claim `∃ Def : α → Prop, ∀ x, Def x → Target x` that withholds `Def`
    holds unconditionally for every `Target` by setting `Def := Target`. -/
theorem withheld_definition_is_tautological {α : Type} (Target : α → Prop) :
    ∃ Def : α → Prop, ∀ x : α, Def x → Target x :=
  ⟨Target, fun _ hx => hx⟩

/-! ### `#audit_witness` Metaprogramming Command -/

section AuditCommand

open Lean Elab Command Meta

private def targetHead : Expr → Name
  | .forallE _ _ body _ => targetHead body
  | e => e.getAppFn.constName? |>.getD .anonymous

/-- Checks whether the environment contains any top-level declaration whose return type
    head matches `structName` (excluding `structName.mk` and internal declarations). -/
def hasGlobalInhabitant (env : Environment) (structName : Name) : Bool :=
  env.constants.fold (init := false) fun found name cinfo =>
    if found then true
    else if name == structName ++ `mk || name.isInternal then false
    else targetHead cinfo.type == structName

/-- Recursively extracts all `Prop`-typed leaf fields from a structure and its nested structures. -/
partial def collectPropObligations (structName : Name) (prefixPath : String := "") :
    MetaM (Array (String × Expr)) := do
  let env ← getEnv
  let some info := getStructureInfo? env structName | return #[]
  let mut acc := #[]
  for field in info.fieldNames do
    let projName := structName ++ field
    let some cinfo := env.find? projName | continue
    let path := if prefixPath.isEmpty then field.toString else s!"{prefixPath}.{field}"
    let found ← forallTelescopeReducing cinfo.type fun _ body => do
      if ← isProp body then
        return #[(path, body)]
      else if let some subStruct := body.getAppFn.constName? then
        if isStructure env subStruct then
          collectPropObligations subStruct path
        else
          return #[]
      else
        return #[]
    acc := acc ++ found
  return acc

elab "#audit_witness " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some cinfo := env.find? name | throwError "Declaration `{name}` not found."
  liftTermElabM do
    forallTelescopeReducing cinfo.type fun fvars _ => do
      let mut foundWitness := false
      for fvar in fvars do
        let fty ← inferType fvar
        if let some structName := fty.getAppFn.constName? then
          if isStructure env structName then
            foundWitness := true
            let inhabited := hasGlobalInhabitant env structName
            let status := if inhabited then "[INHABITED]" else "[UNINHABITED WITNESS]"
            logInfo m!"{status} Binder `{← fvar.fvarId!.getUserName}` has structure type `{structName}`."
            let obligations ← collectPropObligations structName
            for (path, propExpr) in obligations do
              logInfo m!"  └─ [SMUGGLED PROP FIELD] `{structName}.{path}` : {propExpr}"
      if !foundWitness then
        logInfo m!"[OK] `{name}` takes no structure-bundled witness binders."

end AuditCommand

end MetaCodex.Abstractions
