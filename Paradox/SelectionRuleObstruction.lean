/-!
# SelectionRuleObstruction: Fibration Sections, Ultrametric Fiber Isolation, and External Selection

Intentionally `sorry`-free and pure Lean 4 core (zero Mathlib dependencies), formalizing:
1. **Fibration Skeleton (`π : S → B`):** Total space `S`, base `B`, substrate fibers `π⁻¹(b)`,
   recursion-rate assignment `r : B → RateClass`, and local sections `σ : B' → S`, bridged
   directly to `FibrationProjectedSystem` (`toProjectedSystem`).
2. **Non-Archimedean Fiber Isolation:** Under an ultrametric base distance, distinct substrate
   fibers and closed/open metric balls are strictly disjoint so sections cannot suffer
   Archimedean midpoint drift.
3. **Ontological Selection-Rule & "Right Definition" Obstruction:** Any internal rule or
   predicate `IsRightDef : S → Prop` attempting to generate a unique section `σ` without
   an external ambient selector either collapses into vacuity (accepting distinct fiber states
   equally, yielding `SharesFiberShadow` and unidentifiability of the fiber carrier) or
   requires an external symmetry-breaking structure `S'` whose own selection rule remains
   unchosen.
4. **Non-Effective Constant / Height Vacuity (`abc` / Vojta Statement Audit):** An unquantified
   existential constant `∃ C, ∀ x, height x ≤ C + bound x` is trivially inhabited and satisfies
   an uncoupled existential bound without constraining finite heights.
-/

namespace MetaCodex.Paradox

/-- Growth / recursion rate classes `r : B → RateClass` over the base `B`
    (reserved for later continuum-period / capture-rate wiring). -/
inductive RateClass where
  | linear
  | exponential
  | factorial
  | catalan
  deriving DecidableEq, Repr

/-- **Fibration Skeleton:**
    Total space `S`, base `B`, projection `π : S → B`, and recursion rate `r : B → RateClass`. -/
structure SubstrateFibration (S B : Type) where
  proj : S → B
  rate : B → RateClass

/-- Projected system view of a fibration over an explicit validity predicate `isValid : S → Prop`. -/
structure FibrationProjectedSystem (S B : Type) where
  isValid : S → Prop
  project : S → B

/-- Bridges `SubstrateFibration` directly into `FibrationProjectedSystem`
    given an explicit validity predicate `isValid : S → Prop` (use `fun _ => True` for the
    always-valid specialization). -/
def SubstrateFibration.toProjectedSystem {S B : Type} (F : SubstrateFibration S B)
    (isValid : S → Prop := fun _ => True) :
    FibrationProjectedSystem S B where
  isValid := isValid
  project := F.proj

/-- An inhabitant of a projected fibration fiber over `target : B`. -/
structure FibrationArtifact {S B : Type} (sys : FibrationProjectedSystem S B) (target : B) where
  carrier : S
  valid : sys.isValid carrier
  projectsTo : sys.project carrier = target

/-- Two distinct carriers sharing the exact same projection shadow `target : B`. -/
def SharesFiberShadow {S B : Type} (sys : FibrationProjectedSystem S B) (target : B) : Prop :=
  ∃ (a₁ a₂ : FibrationArtifact sys target), a₁.carrier ≠ a₂.carrier

/-- A local section `σ` defined on a subset/predicate `B' : B → Prop` satisfying `π(σ(b)) = b`. -/
structure LocalSection {S B : Type} (F : SubstrateFibration S B) (B' : B → Prop) where
  sec : (b : B) → B' b → S
  is_section : ∀ b (hb : B' b), F.proj (sec b hb) = b

/-- **Ultrametric Base Metric (No Cross-Fiber Averaging Drift):**
    Strong triangle inequality `d(b₁, b₃) ≤ max(d(b₁, b₂), d(b₂, b₃))` on the base `B`. -/
structure UltrametricBase (B : Type) where
  dist : B → B → Nat
  dist_symm : ∀ x y, dist x y = dist y x
  strong_triangle : ∀ x y z, dist x z ≤ max (dist x y) (dist y z)

/-- **Theorem 1 (Non-Archimedean Fiber Isolation):**
    If two base substrates `b₁, b₂` are separated by `d(b₁, b₂) > r`, their closed metric
    neighborhoods of radius `r` are strictly disjoint—so points in `π⁻¹(b₁)` and `π⁻¹(b₂)`
    cannot average into a midpoint fiber without violating the ultrametric bound. -/
theorem ultrametric_fiber_isolation {S B : Type}
    (F : SubstrateFibration S B) (U : UltrametricBase B)
    (s₁ s₂ : S) (r : Nat)
    (hSep : r < U.dist (F.proj s₁) (F.proj s₂)) :
    ∀ b_mid : B, ¬ (U.dist (F.proj s₁) b_mid ≤ r ∧ U.dist (F.proj s₂) b_mid ≤ r) := by
  intro b_mid ⟨h₁, h₂⟩
  have h₂' : U.dist b_mid (F.proj s₂) ≤ r := by
    rw [U.dist_symm]
    exact h₂
  have hTri := U.strong_triangle (F.proj s₁) b_mid (F.proj s₂)
  simp only [Nat.max_def] at hTri
  split at hTri <;> omega

/-- **Corollary 1 (Disjoint Open Metric Balls on Ultrametric Base):**
    Any two base points separated by `d(b₁, b₂) ≥ r` have disjoint open balls
    `{ b | d(bᵢ, b) < r }`, matching continuum-grid separation language. -/
theorem ultrametric_open_balls_disjoint {B : Type}
    (U : UltrametricBase B) (b₁ b₂ : B) (r : Nat)
    (hSep : r ≤ U.dist b₁ b₂) :
    ∀ b_mid : B, ¬ (U.dist b₁ b_mid < r ∧ U.dist b₂ b_mid < r) := by
  intro b_mid ⟨h₁, h₂⟩
  have h₂' : U.dist b_mid b₂ < r := by
    rw [U.dist_symm]
    exact h₂
  have hTri := U.strong_triangle b₁ b_mid b₂
  simp only [Nat.max_def] at hTri
  split at hTri <;> omega

/-- **Theorem 2 (Internal Selection-Rule Obstruction):**
    Suppose a fiber over `b₀ : B` contains at least two distinct states `s₁ ≠ s₂` (`π s₁ = π s₂ = b₀`).
    No internal symmetry-respecting map `internalRule : S → S` (commuting with fiber automorphisms)
    can uniquely select `s₁` over `s₂` inside `S`. -/
theorem internal_selection_rule_obstruction {S B : Type}
    (F : SubstrateFibration S B) (b₀ : B) (s₁ s₂ : S)
    (hFib₁ : F.proj s₁ = b₀) (hFib₂ : F.proj s₂ = b₀) (hNe : s₁ ≠ s₂)
    (swap : S → S) (hSwap₁ : swap s₁ = s₂)
    (internalRule : S → S)
    (hEquiv : ∀ s, internalRule (swap s) = swap (internalRule s))
    (hConstOnFiber : internalRule s₁ = internalRule s₂) :
    internalRule s₁ ≠ s₁ := by
  intro hSel
  have h1 : internalRule (swap s₁) = swap (internalRule s₁) := hEquiv s₁
  rw [hSwap₁, hConstOnFiber, hSel, hSwap₁] at h1
  exact hNe h1

/-- **Theorem 3 (Meta-Tower Regression Obstruction):**
    If specifying a selection rule for level `n` requires a lifted fibration `F_{n+1}` with
    its own unchosen section at level `n + 1`, then at every finite stage `n` there remains
    an external unformalized selection choice (no terminal internal closure). -/
theorem selection_tower_never_closes
    (HasUnchosenSelector : Nat → Prop)
    (hLift : ∀ n, HasUnchosenSelector n → HasUnchosenSelector (n + 1))
    (hBase : HasUnchosenSelector 0) :
    ∀ n : Nat, HasUnchosenSelector n := by
  intro n
  induction n with
  | zero => exact hBase
  | succ k ih => exact hLift k ih

/-- **Theorem 4 ("Right Definition" Dichotomy — Vacuity vs. External Selector):**
    Any internal predicate `IsRightDef : S → Prop` invariant under a fiber swap `swap s₁ = s₂`
    either admits both `s₁` and `s₂` (failing unique selection via vacuity) or rejects both—it
    can never canonically isolate `s₁` without breaking fiber symmetry externally. -/
theorem right_definition_cannot_uniquely_select {S : Type}
    (s₁ s₂ : S) (swap : S → S) (hSwap : swap s₁ = s₂)
    (IsRightDef : S → Prop)
    (hInv : ∀ s, IsRightDef s ↔ IsRightDef (swap s)) :
    ¬ (IsRightDef s₁ ∧ ¬ IsRightDef s₂) := by
  intro ⟨h1, hNot2⟩
  have h2 : IsRightDef s₂ := by
    rw [← hSwap]
    exact (hInv s₁).mp h1
  exact hNot2 h2

/-- **Bridge Lemma 1 (Shared Fiber Shadow):**
    When `IsRightDef` accepts `s₁` and is invariant under a fiber-preserving swap `swap s₁ = s₂`
    (`s₁ ≠ s₂`), both `s₁` and `s₂` inhabit `FibrationArtifact (F.toProjectedSystem IsRightDef)`
    over the exact same target `F.proj s₁` (`SharesFiberShadow`). -/
theorem right_definition_induces_shared_shadow {S B : Type}
    (F : SubstrateFibration S B) (s₁ s₂ : S) (hNe : s₁ ≠ s₂)
    (hFib : F.proj s₁ = F.proj s₂)
    (swap : S → S) (hSwap : swap s₁ = s₂)
    (IsRightDef : S → Prop)
    (hInv : ∀ s, IsRightDef s ↔ IsRightDef (swap s))
    (h1 : IsRightDef s₁) :
    SharesFiberShadow (F.toProjectedSystem IsRightDef) (F.proj s₁) := by
  refine ⟨
    { carrier := s₁, valid := h1, projectsTo := rfl },
    { carrier := s₂,
      valid := by rw [← hSwap]; exact (hInv s₁).mp h1,
      projectsTo := hFib.symm },
    hNe⟩

/-- **Corollary 2 (Fiber Unidentifiability Under Internal Symmetry):**
    Under the hypotheses of `right_definition_induces_shared_shadow`, no uniform reconstruction
    claim on `FibrationArtifact (F.toProjectedSystem IsRightDef) (F.proj s₁)` can uniquely
    identify the carrier (`a.carrier = s₁`). -/
theorem internal_rule_cannot_force_identifiability {S B : Type}
    (F : SubstrateFibration S B) (s₁ s₂ : S) (hNe : s₁ ≠ s₂)
    (hFib : F.proj s₁ = F.proj s₂)
    (swap : S → S) (hSwap : swap s₁ = s₂)
    (IsRightDef : S → Prop)
    (hInv : ∀ s, IsRightDef s ↔ IsRightDef (swap s))
    (h1 : IsRightDef s₁) :
    ¬ ∀ a : FibrationArtifact (F.toProjectedSystem IsRightDef) (F.proj s₁),
      a.carrier = s₁ := by
  intro hAll
  have h2 : FibrationArtifact (F.toProjectedSystem IsRightDef) (F.proj s₁) :=
    { carrier := s₂,
      valid := by rw [← hSwap]; exact (hInv s₁).mp h1,
      projectsTo := hFib.symm }
  exact hNe (hAll h2).symm

/-- **Theorem 5 (Non-Effective Constant Vacuity for `abc` / Vojta Statement Audits):**
    For any finite candidate height `H_cand` and radical bound `R_rad`, an unquantified
    existential constant `∃ C : Nat, H_cand ≤ C + R_rad` is trivially satisfiable by choosing
    `C = H_cand`. -/
theorem non_effective_constant_trivially_inhabited (H_cand R_rad : Nat) :
    ∃ C : Nat, H_cand ≤ C + R_rad := by
  refine ⟨H_cand, ?_⟩
  omega

/-- Uncoupled existential interface where an existential parameter `C` absorbs an arbitrary
    candidate height `H_cand` relative to `R_rad` without finite-scale coupling. -/
def UncoupledConstantInterface (H_cand R_rad : Nat) : Prop :=
  ∃ C : Nat, H_cand ≤ C + R_rad

/-- **Bridge Lemma 2 (Uncoupled Constant Interface):**
    Directly instantiates `UncoupledConstantInterface`, proving that an unquantified constant
    absorbs arbitrary candidate heights without coupling. -/
theorem non_effective_constant_is_uncoupled (H_cand R_rad : Nat) :
    UncoupledConstantInterface H_cand R_rad :=
  ⟨H_cand, by omega⟩

end MetaCodex.Paradox
