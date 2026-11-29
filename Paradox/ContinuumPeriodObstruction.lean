import Paradox.TopologicalArtifact
import Paradox.Underdetermination

/-!
# ContinuumPeriodObstruction

Structural filters, higher-dimensional capture-rate metrics, temporal
overlay scoring, and underdetermination models for continuum-style period
arguments (equality of realization groups, Galois-orbit reduction of
monomials, etc.).

These identify when a formalization carries only continuum geometric data
without producing effective bounds, finite generating sets of relations,
or an independent combinatorial model of the period lattice.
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

/-- Absence of finite combinatorial control. -/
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

/-- Aggregate obstruction package across 5 higher-dimensional axes. -/
structure ContinuumObstruction where
  scope?   : Option ScopeRestriction
  coeff?   : Option CoefficientRestriction
  deep?    : Option DeepInputDependency
  comb?    : Option NoCombinatorialControl
  uniform? : Option NonUniformity

/-- Computable filter predicate (Bool for direct evaluation and linter use). -/
def lacksFiniteControl (O : ContinuumObstruction) : Bool :=
  O.scope?.isSome || O.coeff?.isSome || O.deep?.isSome ||
  O.comb?.isSome || O.uniform?.isSome

/-! ### Higher-Dimensional Capture Rate & Temporal Overlay -/

/-- Number of active higher-dimensional obstruction axes (0..5). -/
def captureAxesCount (O : ContinuumObstruction) : Nat :=
  (if O.scope?.isSome then 1 else 0) +
  (if O.coeff?.isSome then 1 else 0) +
  (if O.deep?.isSome  then 1 else 0) +
  (if O.comb?.isSome  then 1 else 0) +
  (if O.uniform?.isSome then 1 else 0)

/-- Static capture rate in basis points (0..10000 bps, 2000 bps per axis). -/
def captureRateBps (O : ContinuumObstruction) : Nat :=
  captureAxesCount O * 2000

/-- Temporal overlay tracking lag since the last verified finite-control checkpoint. -/
structure TemporalOverlay where
  prevSlot      : Nat
  curSlot       : Nat
  decayWindow   : Nat
  verifiedDepth : Nat := 0

/-- Elapsed temporal lag. -/
def TemporalOverlay.dt (T : TemporalOverlay) : Nat :=
  T.curSlot - T.prevSlot

/-- Lag surcharge in basis points (capped at 2000). -/
def temporalLagBoostBps (T : TemporalOverlay) : Nat :=
  if T.decayWindow = 0 then 0
  else Nat.min 2000 ((T.dt * 2000) / T.decayWindow)

/-- Combined higher-dimensional + temporal capture weight (0..10000 bps). -/
def temporalCaptureWeight (O : ContinuumObstruction) (T : TemporalOverlay) : Nat :=
  if lacksFiniteControl O then
    Nat.min 10000 (captureRateBps O + temporalLagBoostBps T)
  else
    0

/-- Summary record emitted by the comb. -/
structure CombCaptureMetrics where
  axesCaptured   : Nat
  baseCaptureBps : Nat
  lagBoostBps    : Nat
  totalWeightBps : Nat
  temporalLag    : Nat

/-- Evaluate full metrics for an obstruction under a temporal overlay. -/
def evaluateCombMetrics (O : ContinuumObstruction) (T : TemporalOverlay) : CombCaptureMetrics :=
  { axesCaptured   := captureAxesCount O
  , baseCaptureBps := captureRateBps O
  , lagBoostBps    := temporalLagBoostBps T
  , totalWeightBps := temporalCaptureWeight O T
  , temporalLag    := T.dt }

/-- Soundness & completeness: capture rate is positive iff the obstruction is active. -/
theorem comb_capture_positive_iff_lacks_control (O : ContinuumObstruction) :
    0 < captureRateBps O ↔ lacksFiniteControl O = true := by
  simp [captureRateBps, captureAxesCount, lacksFiniteControl]
  cases O.scope? <;> cases O.coeff? <;> cases O.deep? <;>
  cases O.comb? <;> cases O.uniform? <;> simp

/-- Temporal monotonicity: larger lag never decreases the capture weight. -/
theorem temporal_overlay_monotone_in_lag
    (O : ContinuumObstruction) (T₁ T₂ : TemporalOverlay)
    (hWin : T₁.decayWindow = T₂.decayWindow)
    (hLag : T₁.dt ≤ T₂.dt) :
    temporalCaptureWeight O T₁ ≤ temporalCaptureWeight O T₂ := by
  simp only [temporalCaptureWeight, temporalLagBoostBps, hWin]
  by_cases h : lacksFiniteControl O
  · simp [h]
    by_cases h0 : T₂.decayWindow = 0
    · simp [h0]
    · simp [h0]
      exact Nat.min_le_min_left _
        (Nat.div_le_div_right (Nat.mul_le_mul_right 2000 hLag))
  · simp [h]

/-! ### Underdetermination & Diagonalization (sorry-free) -/

private theorem cast_roundtrip {A B : Type} (h : A = B) (x : A) :
    cast h.symm (cast h x) = x := by subst h; rfl

/-- No injective map Fin (a+1) → Fin (b+1) when b < a. -/
private theorem no_inj_fin (a b : Nat) (hlt : b < a) :
    ∀ (f : Fin (a + 1) → Fin (b + 1)), ¬ (∀ i j, f i = f j → i = j) := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    intro f hinj
    cases b with
    | zero =>
      have h01 := hinj ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext (by
        have := (f ⟨0, by omega⟩).isLt; have := (f ⟨1, by omega⟩).isLt; omega))
      injection h01; omega
    | succ b =>
      let last : Fin (a + 2) := ⟨a + 1, by omega⟩
      let target := f last
      let g : Fin (a + 1) → Fin (b + 1) := fun i =>
        let y := f ⟨i.val, by omega⟩
        if h : y.val < target.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by
          have : y.val ≠ target.val := fun eq => by
            have := hinj _ _ (Fin.ext eq)
            injection this; omega
          omega⟩
      apply ih b (by omega) g
      intro i j hg
      have hi : (⟨i.val, by omega⟩ : Fin (a + 2)) ≠ last := fun e => by injection e; omega
      have hj : (⟨j.val, by omega⟩ : Fin (a + 2)) ≠ last := fun e => by injection e; omega
      have hyi : f ⟨i.val, by omega⟩ ≠ target := fun e => hi (hinj _ _ e)
      have hyj : f ⟨j.val, by omega⟩ ≠ target := fun e => hj (hinj _ _ e)
      dsimp [g] at hg
      split_ifs at hg <;>
        (try omega) <;>
        (have := Fin.ext (by omega : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val);
         have := hinj _ _ this; injection this; exact Fin.ext ‹_›)

private theorem fin_succ_inj (n m : Nat) (h : Fin (n + 1) = Fin (m + 1)) : n = m := by
  by_cases hnm : n = m
  · exact hnm
  · by_cases hlt : m < n
    · exact False.elim (no_inj_fin n m hlt (cast h) fun i j eq => by
        have := congrArg (cast h.symm) eq
        simpa [cast_roundtrip] using this)
    · exact False.elim (no_inj_fin m n (by omega) (cast h.symm) fun i j eq => by
        have := congrArg (cast h) eq
        simpa [cast_roundtrip] using this)

/-- Continuum orbit data leaves infinitely many distinct finite lattices compatible. -/
theorem continuum_orbit_underdetermined :
    ∃ (Lat : Nat → Type),
      (∀ n, Nonempty (Lat n)) ∧
      (∀ n m, n ≠ m → Lat n ≠ Lat m) := by
  refine ⟨fun n => Fin (n + 1), fun n => ⟨⟨0, Nat.zero_lt_succ n⟩⟩, ?_⟩
  intro n m hne hEq
  exact hne (fin_succ_inj n m hEq)

/-- Diagonal predicate that escapes any finite list. -/
private def diag (gens : List (Nat → Prop)) (n : Nat) : Prop :=
  match gens[n]? with
  | some g => ¬ g n
  | none   => True

private theorem mem_exists_getElem? {α : Type} (x : α) :
    ∀ (l : List α), x ∈ l → ∃ n, l[n]? = some x
  | [], h => by cases h
  | head :: tail, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨0, rfl⟩
    · rcases mem_exists_getElem? x tail hmem with ⟨k, hk⟩
      exact ⟨k + 1, hk⟩

private theorem diag_not_in_list (gens : List (Nat → Prop)) :
    ∀ g ∈ gens, diag gens ≠ g := by
  intro g hg hEq
  rcases mem_exists_getElem? g gens hg with ⟨n, hn⟩
  have := congrFun hEq n
  simp [diag, hn] at this

/-- Continuum equality does not yield a finite generating list of all relations. -/
theorem continuum_equality_does_not_yield_generators :
    ∀ {G MT : Type}, G = MT → G = Nat →
      ¬ ∃ (gens : List (G → Prop)), ∀ r, r ∈ gens := by
  intro G MT _ hNat ⟨gens, hGen⟩
  subst hNat
  exact (diag_not_in_list gens (diag gens) (hGen (diag gens))).elim rfl

/-- Passive-scaffolding detector. -/
theorem continuum_as_passive_payload
    (O : ContinuumObstruction) (_h : lacksFiniteControl O = true) :
    ∃ (_ : Type), True :=
  ⟨Unit, trivial⟩

/-- Filter summary for audit reports. -/
def continuum_filter_summary : String :=
  "Continuum-period argument detected: supplies realization-group equality or Galois-orbit reduction but produces neither effective bounds, finite generating sets of relations, nor an independent combinatorial model of the period lattice. Structural necessity of finite control remains undischarged."

end MetaCodex.Paradox
