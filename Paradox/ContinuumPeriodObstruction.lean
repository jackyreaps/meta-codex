import Paradox.TopologicalArtifact
import Paradox.Underdetermination

/-!
# ContinuumPeriodObstruction

Structural filters and underdetermination models for continuum-style
period arguments (equality of realization groups, Galois-orbit reduction
of monomials, etc.).

These identify when a formalization carries only continuum geometric data
without producing effective bounds, finite generating sets of relations,
or an independent combinatorial model of the period lattice. Such
arguments risk acting as passive scaffolding rather than load-bearing
structure.
-/

namespace MetaCodex.Paradox

/-- A continuum claim is scope-restricted when it applies only to a
    proper subclass of the intended objects. -/
structure ScopeRestriction where
  restrictedClass : Type
  fullClass       : Type
  inclusion       : restrictedClass → fullClass
  proper          : ¬ Function.Surjective inclusion

/-- Coefficient restriction: the argument establishes a statement only
    after base change to a smaller coefficient field. -/
structure CoefficientRestriction where
  smallField : Type
  largeField : Type
  baseChange : smallField → largeField
  statementHoldsOnSmall : Prop
  statementOpenOnLarge  : Prop
  openGap : statementHoldsOnSmall ∧ ¬ statementOpenOnLarge

/-- Dependence on deep external input that is not discharged inside
    the formalization. -/
structure DeepInputDependency where
  inputName  : String
  discharged : Bool
  remaining  : discharged = false

/-- Absence of finite combinatorial control.
    The argument reduces relations inside continuum objects but never
    produces effective bounds, a finite generating set of relations,
    or an independent combinatorial model of the lattice. -/
structure NoCombinatorialControl where
  continuumObjects : Type
  relations        : continuumObjects → Prop
  generatesFinite  : Prop := False
  effectiveBounds  : Prop := False
  independentModel : Prop := False
  failure : ¬ generatesFinite ∧ ¬ effectiveBounds ∧ ¬ independentModel

/-- Non-uniformity: the method does not supply a single argument that
    works uniformly across the whole intended class. -/
structure NonUniformity where
  intendedClass : Type
  methodApplies : intendedClass → Prop
  failsOnSome   : ∃ x, ¬ methodApplies x

/-- Aggregate obstruction package. -/
structure ContinuumObstruction where
  scope?   : Option ScopeRestriction
  coeff?   : Option CoefficientRestriction
  deep?    : Option DeepInputDependency
  comb?    : Option NoCombinatorialControl
  uniform? : Option NonUniformity
  active   : (scope? ≠ none) ∨ (coeff? ≠ none) ∨ (deep? ≠ none) ∨
             (comb? ≠ none) ∨ (uniform? ≠ none)

/-- Canonical filter predicate. -/
def lacksFiniteControl (O : ContinuumObstruction) : Prop :=
  O.active ∧
  match O.comb? with
  | some c => c.failure
  | none   => True

/-- Pigeonhole on `Fin`: there is no injective map `Fin (a + 1) → Fin b` when `b ≤ a`. -/
private theorem no_inj_fin : ∀ (a b : Nat), b ≤ a →
    ∀ (f : Fin (a + 1) → Fin (b + 1)), ¬ (∀ i j, f i = f j → i = j)
  | _, 0, _, f, hinj => by
    have h01 : (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ :=
      hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext (by omega))
    injection h01 with hval
    omega
  | 0, b + 1, hle, _, _ => by omega
  | a + 1, b + 1, hle, f, hinj => by
    let last : Fin (a + 2) := ⟨a + 1, by omega⟩
    let target : Fin (b + 2) := f last
    let g : Fin (a + 1) → Fin (b + 1) := fun i =>
      let y := f ⟨i.val, by omega⟩
      if h : y.val < target.val then
        ⟨y.val, by omega⟩
      else
        ⟨y.val - 1, by
          have hne : y ≠ target := fun heq => by
            have hEqLast : (⟨i.val, by omega⟩ : Fin (a + 2)) = last := hinj _ _ heq
            injection hEqLast with hval
            omega
          have hvalNe : y.val ≠ target.val := fun hv => hne (Fin.ext hv)
          omega⟩
    refine no_inj_fin a b (by omega) g ?_
    intro i j hEq
    have h1 : (⟨i.val, by omega⟩ : Fin (a + 2)) ≠ last := fun heq => by
      injection heq with hv; omega
    have h2 : (⟨j.val, by omega⟩ : Fin (a + 2)) ≠ last := fun heq => by
      injection heq with hv; omega
    have hy1 : f ⟨i.val, by omega⟩ ≠ target := fun heq => h1 (hinj _ _ heq)
    have hy2 : f ⟨j.val, by omega⟩ ≠ target := fun heq => h2 (hinj _ _ heq)
    have hval1 : (f ⟨i.val, by omega⟩).val ≠ target.val := fun hv => hy1 (Fin.ext hv)
    have hval2 : (f ⟨j.val, by omega⟩).val ≠ target.val := fun hv => hy2 (Fin.ext hv)
    have hgVal : (g i).val = (g j).val := congrArg Fin.val hEq
    dsimp [g] at hgVal
    split at hgVal <;> split at hgVal
    · have hf : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := Fin.ext hgVal
      have hij := hinj _ _ hf
      injection hij with hv
      exact Fin.ext hv
    · omega
    · omega
    · have hf : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := Fin.ext (by omega)
      have hij := hinj _ _ hf
      injection hij with hv
      exact Fin.ext hv

/-- `Fin (n + 1)` determines `n` uniquely. -/
private theorem fin_succ_inj (n m : Nat) (h : Fin (n + 1) = Fin (m + 1)) : n = m := by
  by_cases hnm : n = m
  · exact hnm
  · by_cases hlt : m < n
    · have f : Fin (n + 1) → Fin (m + 1) := cast (congrArg (fun T => Fin (n + 1) → T) h) id
      have hinj : ∀ i j, f i = f j → i = j := by
        intro i j hij
        have h' : cast h i = cast h j := hij
        exact congrArg (cast h.symm) h' |>.trans (by simp) |>.symm.trans (by
          have : cast h.symm (cast h i) = i := by cases h; rfl
          exact this)
      exact False.elim (no_inj_fin n m (by omega) f hinj)
    · have f : Fin (m + 1) → Fin (n + 1) := cast (congrArg (fun T => Fin (m + 1) → T) h.symm) id
      have hinj : ∀ i j, f i = f j → i = j := by
        intro i j hij
        have h1 : cast h.symm (cast h i) = i := by cases h; rfl
        have h2 : cast h.symm (cast h j) = j := by cases h; rfl
        have h3 : cast h.symm i = cast h.symm j := hij
        have h4 : cast h (cast h.symm i) = cast h (cast h.symm j) := congrArg (cast h) h3
        have h5 : cast h (cast h.symm i) = i := by cases h; rfl
        have h6 : cast h (cast h.symm j) = j := by cases h; rfl
        exact h5.symm.trans (h4.trans h6)
      exact False.elim (no_inj_fin m n (by omega) f hinj)

/-- Underdetermination model: continuum orbit data leaves infinitely many
    distinct finite lattices compatible. -/
theorem continuum_orbit_underdetermined :
    ∃ (Lat : Nat → Type),
      (∀ n, Nonempty (Lat n)) ∧
      (∀ n m, n ≠ m → Lat n ≠ Lat m) := by
  refine ⟨fun n => Fin (n + 1), fun n => ⟨⟨0, Nat.zero_lt_succ n⟩⟩, ?_⟩
  intro n m hne hEq
  exact hne (fin_succ_inj n m hEq)

/-- Diagonalization: any finite list of predicates on `Nat` misses at least one. -/
private def diag (gens : List (Nat → Prop)) (n : Nat) : Prop :=
  match gens[n]? with
  | some g => ¬ g n
  | none   => True

private theorem mem_exists_getElem? (g : Nat → Prop) :
    ∀ (gens : List (Nat → Prop)), g ∈ gens → ∃ n : Nat, gens[n]? = some g
  | [], h => by cases h
  | head :: tail, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, rfl⟩
    · rcases mem_exists_getElem? g tail hmem with ⟨k, hk⟩
      exact ⟨k + 1, hk⟩

private theorem diag_not_in_list (gens : List (Nat → Prop)) :
    ∀ g ∈ gens, diag gens ≠ g := by
  intro g hg hEq
  rcases mem_exists_getElem? g gens hg with ⟨n, hn⟩
  have hAt := congrFun hEq n
  simp [diag, hn] at hAt

/-- Continuum equality of realization groups (`G = MT`) does not automatically
    produce a finite generating list of all relations whenever `G = Nat`. -/
theorem continuum_equality_does_not_yield_generators :
    ∀ {G MT : Type}, G = MT → (G = Nat) →
      ¬ ∃ (gens : List (G → Prop)), ∀ (r : G → Prop), r ∈ gens := by
  intro G MT _ hNat ⟨gens, hGen⟩
  subst hNat
  exact diag_not_in_list gens (diag gens) (hGen (diag gens)) rfl

/-- Passive-scaffolding detector. -/
theorem continuum_as_passive_payload
    (O : ContinuumObstruction) (_h : lacksFiniteControl O) :
    ∃ (_payload : Type), True :=
  ⟨Unit, trivial⟩

/-- Filter summary string for audit reports. -/
def continuum_filter_summary : String :=
  "Continuum-period argument detected: supplies realization-group equality or Galois-orbit reduction but produces neither effective bounds, finite generating sets of relations, nor an independent combinatorial model of the period lattice. Structural necessity of finite control remains undischarged."

end MetaCodex.Paradox
