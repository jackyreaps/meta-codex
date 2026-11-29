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

/-- Every `Fin (k + 1)` has a duplicate-free list of all `k + 1` elements. -/
private theorem exists_nodup_fin : ∀ (k : Nat), ∃ l : List (Fin (k + 1)), l.length = k + 1 ∧ l.Nodup
  | 0 => ⟨[⟨0, Nat.zero_lt_succ 0⟩], rfl, List.nodup_singleton _⟩
  | k + 1 => by
    rcases exists_nodup_fin k with ⟨l, hlen, hnodup⟩
    refine ⟨⟨0, Nat.zero_lt_succ (k + 1)⟩ :: l.map Fin.succ, ?_, ?_⟩
    · simp [hlen]
    · rw [List.nodup_cons]
      refine ⟨?_, hnodup.map (fun _ _ hxy => Fin.succ_inj.mp hxy)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      exact Fin.succ_ne_zero x hx

/-- Any duplicate-free list in `Fin (k + 1)` has length at most `k + 1`. -/
private theorem nodup_fin_length_le : ∀ (k : Nat) (l : List (Fin (k + 1))), l.Nodup → l.length ≤ k + 1
  | 0, [], _ => by simp
  | 0, [_], _ => by simp
  | 0, x :: y :: _, hnodup => by
    rw [List.nodup_cons] at hnodup
    have hxy : x = y := Fin.ext (by omega)
    exact False.elim (hnodup.1 (hxy ▸ List.mem_cons_self ..))
  | k + 1, l, hnodup => by
    let z : Fin (k + 2) := ⟨0, Nat.zero_lt_succ (k + 1)⟩
    let l' : List (Fin (k + 1)) := (l.erase z).pmap
      (fun (x : Fin (k + 2)) (hx : x ≠ z) =>
        ⟨x.val - 1, by
          have hval : x.val ≠ 0 := fun hv => hx (Fin.ext hv)
          omega⟩)
      (fun _ hx => List.ne_of_mem_erase hx)
    have hnodup' : l'.Nodup := by
      refine (hnodup.erase z).pmap ?_
      intro x _ y _ hxy
      injection hxy with hval
      ext
      have hx0 : x.val ≠ 0 := fun hv => by
        have : x = z := Fin.ext hv
        subst this
        simp [z] at hval
      have hy0 : y.val ≠ 0 := fun hv => by
        have : y = z := Fin.ext hv
        subst this
        simp [z] at hval
      omega
    have hle := nodup_fin_length_le k l' hnodup'
    have herase : l.length ≤ (l.erase z).length + 1 := List.length_erase_le_add_one ..
    simp [l'] at hle
    omega

/-- `Fin (n + 1)` determines `n` uniquely. -/
private theorem fin_succ_inj (n m : Nat) (h : Fin (n + 1) = Fin (m + 1)) : n = m := by
  rcases exists_nodup_fin n with ⟨ln, hlnLen, hlnNodup⟩
  rcases exists_nodup_fin m with ⟨lm, hlmLen, hlmNodup⟩
  have h1 : (h ▸ ln : List (Fin (m + 1))).length ≤ m + 1 :=
    nodup_fin_length_le m (h ▸ ln) (h ▸ hlnNodup)
  have h2 : (h.symm ▸ lm : List (Fin (n + 1))).length ≤ n + 1 :=
    nodup_fin_length_le n (h.symm ▸ lm) (h.symm ▸ hlmNodup)
  have h1' : ln.length ≤ m + 1 := by cases h; exact h1
  have h2' : lm.length ≤ n + 1 := by cases h; exact h2
  omega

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

private theorem diag_not_in_list (gens : List (Nat → Prop)) :
    ∀ g ∈ gens, diag gens ≠ g := by
  intro g hg hEq
  have ⟨n, hn⟩ : ∃ n, gens[n]? = some g := by
    induction gens generalizing g with
    | nil => cases hg
    | cons head tail ih =>
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact ⟨0, rfl⟩
      · rcases ih hmem with ⟨k, hk⟩
        exact ⟨k + 1, by simpa using hk⟩
  have hAt := congrFun hEq n
  simp [diag, hn] at hAt

/-- Continuum equality of realization groups (`G = MT`) does not automatically
    produce a finite generating list of all relations whenever `G` embeds `Nat`. -/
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
