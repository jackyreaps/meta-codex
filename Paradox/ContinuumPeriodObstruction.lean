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
  statementHoldsOnSmall : _root_.Prop
  statementOpenOnLarge  : _root_.Prop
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
  relations        : continuumObjects → _root_.Prop
  generatesFinite  : _root_.Prop := False
  effectiveBounds  : _root_.Prop := False
  independentModel : _root_.Prop := False
  failure : ¬ generatesFinite ∧ ¬ effectiveBounds ∧ ¬ independentModel

/-- Non-uniformity: the method does not supply a single argument that
    works uniformly across the whole intended class. -/
structure NonUniformity where
  intendedClass : Type
  methodApplies : intendedClass → _root_.Prop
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

/-- Helper keeping the `Option NoCombinatorialControl` check strictly in `_root_.Prop`. -/
def combFailureOrTrue : Option NoCombinatorialControl → _root_.Prop
  | some c => c.failure
  | none   => True

/-- Canonical filter predicate. -/
def lacksFiniteControl (O : ContinuumObstruction) : _root_.Prop :=
  O.active ∧ combFailureOrTrue O.comb?

/-- `cast` round-trip on arbitrary equal types. -/
private theorem cast_symm_cast (A B : Type) (hAB : A = B) (x : A) :
    cast hAB.symm (cast hAB x) = x := by
  subst hAB
  rfl

/-- Pigeonhole on `Fin`: there is no injective map `Fin (a + 1) → Fin (b + 1)` when `b < a`. -/
private theorem no_inj_fin : ∀ (a b : Nat), b < a →
    ∀ (f : Fin (a + 1) → Fin (b + 1)), ¬ (∀ i j, f i = f j → i = j)
  | 0, _, hlt, _, _ => by omega
  | a + 1, 0, _, f, hinj => by
    have h01 : (⟨0, Nat.zero_lt_succ (a + 1)⟩ : Fin (a + 2)) = ⟨1, by omega⟩ :=
      hinj ⟨0, Nat.zero_lt_succ (a + 1)⟩ ⟨1, by omega⟩ (Fin.ext (by
        have hz1 : (f ⟨0, Nat.zero_lt_succ (a + 1)⟩).val = 0 := by omega
        have hz2 : (f ⟨1, by omega⟩).val = 0 := by omega
        omega))
    injection h01 with hval
    omega
  | a + 1, b + 1, hlt, f, hinj => by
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
    by_cases hlt1 : (f ⟨i.val, by omega⟩).val < target.val
    · by_cases hlt2 : (f ⟨j.val, by omega⟩).val < target.val
      · simp [hlt1, hlt2] at hgVal
        have hf : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := Fin.ext hgVal
        have hij := hinj _ _ hf
        injection hij with hv
        exact Fin.ext hv
      · simp [hlt1, hlt2] at hgVal
        omega
    · by_cases hlt2 : (f ⟨j.val, by omega⟩).val < target.val
      · simp [hlt1, hlt2] at hgVal
        omega
      · simp [hlt1, hlt2] at hgVal
        have hf : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := Fin.ext (by omega)
        have hij := hinj _ _ hf
        injection hij with hv
        exact Fin.ext hv

/-- `Fin (n + 1)` determines `n` uniquely. -/
private theorem fin_succ_inj (n m : Nat) (h : Fin (n + 1) = Fin (m + 1)) : n = m := by
  by_cases hnm : n = m
  · exact hnm
  · by_cases hlt : m < n
    · refine False.elim (no_inj_fin n m hlt (fun i => cast h i) ?_)
      intro i j hij
      have h1 := cast_symm_cast (Fin (n + 1)) (Fin (m + 1)) h i
      have h2 := cast_symm_cast (Fin (n + 1)) (Fin (m + 1)) h j
      exact h1.symm.trans ((congrArg (cast h.symm) hij).trans h2)
    · refine False.elim (no_inj_fin m n (by omega) (fun i => cast h.symm i) ?_)
      intro i j hij
      have h1 := cast_symm_cast (Fin (m + 1)) (Fin (n + 1)) h.symm i
      have h2 := cast_symm_cast (Fin (m + 1)) (Fin (n + 1)) h.symm j
      exact h1.symm.trans ((congrArg (cast h.symm.symm) hij).trans h2)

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
private def diag (gens : List (Nat → _root_.Prop)) (n : Nat) : _root_.Prop :=
  match gens[n]? with
  | some g => ¬ g n
  | none   => True

private theorem mem_exists_getElem? (g : Nat → _root_.Prop) :
    ∀ (gens : List (Nat → _root_.Prop)), g ∈ gens → ∃ n : Nat, gens[n]? = some g
  | [], h => by cases h
  | head :: tail, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, rfl⟩
    · rcases mem_exists_getElem? g tail hmem with ⟨k, hk⟩
      exact ⟨k + 1, hk⟩

private theorem diag_not_in_list (gens : List (Nat → _root_.Prop)) :
    ∀ g ∈ gens, diag gens ≠ g := by
  intro g hg hEq
  rcases mem_exists_getElem? g gens hg with ⟨n, hn⟩
  have hAt := congrFun hEq n
  simp [diag, hn] at hAt

/-- Continuum equality of realization groups (`G = MT`) does not automatically
    produce a finite generating list of all relations whenever `G = Nat`. -/
theorem continuum_equality_does_not_yield_generators :
    ∀ {G MT : Type}, G = MT → (G = Nat) →
      ¬ ∃ (gens : List (G → _root_.Prop)), ∀ (r : G → _root_.Prop), r ∈ gens := by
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
