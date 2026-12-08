/-!
# SelectionRuleObstruction: Fibration Sections, Ultrametric Fiber Isolation, and External Selection

Intentionally `sorry`-free and pure Lean 4 core (zero Mathlib dependencies).
-/

namespace MetaCodex.Paradox

/-- Growth / recursion rate classes (reserved for later wiring). -/
inductive RateClass where
  | linear
  | exponential
  | factorial
  | catalan
  deriving DecidableEq, Repr

/-- Fibration skeleton. -/
structure SubstrateFibration (S B : Type) where
  proj : S → B
  rate : B → RateClass

/-- Local projected-system view (self-contained). -/
structure FibrationProjectedSystem (S B : Type) where
  isValid : S → Prop
  project : S → B

def SubstrateFibration.toProjectedSystem {S B : Type}
    (F : SubstrateFibration S B) (isValid : S → Prop := fun _ => True) :
    FibrationProjectedSystem S B where
  isValid := isValid
  project := F.proj

structure FibrationArtifact {S B : Type}
    (sys : FibrationProjectedSystem S B) (target : B) where
  carrier : S
  valid : sys.isValid carrier
  projectsTo : sys.project carrier = target

def SharesFiberShadow {S B : Type}
    (sys : FibrationProjectedSystem S B) (target : B) : Prop :=
  ∃ (a₁ a₂ : FibrationArtifact sys target), a₁.carrier ≠ a₂.carrier

structure LocalSection {S B : Type} (F : SubstrateFibration S B) (B' : B → Prop) where
  sec : (b : B) → B' b → S
  is_section : ∀ b (hb : B' b), F.proj (sec b hb) = b

structure UltrametricBase (B : Type) where
  dist : B → B → Nat
  dist_symm : ∀ x y, dist x y = dist y x
  strong_triangle : ∀ x y z, dist x z ≤ max (dist x y) (dist y z)

/-- Theorem 1: closed balls of radius r around points at distance > r are disjoint. -/
theorem ultrametric_fiber_isolation {S B : Type}
    (F : SubstrateFibration S B) (U : UltrametricBase B)
    (s₁ s₂ : S) (r : Nat)
    (hSep : r < U.dist (F.proj s₁) (F.proj s₂)) :
    ∀ b_mid : B, ¬ (U.dist (F.proj s₁) b_mid ≤ r ∧ U.dist (F.proj s₂) b_mid ≤ r) := by
  intro b_mid ⟨h₁, h₂⟩
  have h₂' : U.dist b_mid (F.proj s₂) ≤ r := by rw [U.dist_symm]; exact h₂
  have hTri := U.strong_triangle (F.proj s₁) b_mid (F.proj s₂)
  have hMax : max (U.dist (F.proj s₁) b_mid) (U.dist b_mid (F.proj s₂)) ≤ r :=
    Nat.max_le.mpr ⟨h₁, h₂'⟩
  have hLe : U.dist (F.proj s₁) (F.proj s₂) ≤ r := Nat.le_trans hTri hMax
  exact Nat.not_le_of_gt hSep hLe

/-- Corollary: open balls of radius r around points at distance ≥ r are disjoint. -/
theorem ultrametric_open_balls_disjoint {B : Type}
    (U : UltrametricBase B) (b₁ b₂ : B) (r : Nat)
    (hSep : r ≤ U.dist b₁ b₂) :
    ∀ b_mid : B, ¬ (U.dist b₁ b_mid < r ∧ U.dist b₂ b_mid < r) := by
  intro b_mid ⟨h₁, h₂⟩
  have h₂' : U.dist b_mid b₂ < r := by rw [U.dist_symm]; exact h₂
  have hTri := U.strong_triangle b₁ b_mid b₂
  have hMax : max (U.dist b₁ b_mid) (U.dist b_mid b₂) < r :=
    Nat.max_lt.mpr ⟨h₁, h₂'⟩
  have hLt : U.dist b₁ b₂ < r := Nat.lt_of_le_of_lt hTri hMax
  exact Nat.not_lt_of_ge hSep hLt

/-- Theorem 2: internal symmetry-respecting rule cannot uniquely select. -/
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
  rw [hSwap₁, ← hConstOnFiber, hSel, hSwap₁] at h1
  exact hNe h1

/-- Theorem 3: selection tower never closes. -/
theorem selection_tower_never_closes
    (HasUnchosenSelector : Nat → Prop)
    (hLift : ∀ n, HasUnchosenSelector n → HasUnchosenSelector (n + 1))
    (hBase : HasUnchosenSelector 0) :
    ∀ n : Nat, HasUnchosenSelector n := by
  intro n
  induction n with
  | zero => exact hBase
  | succ k ih => exact hLift k ih

/-- Theorem 4: right-definition cannot uniquely select under symmetry. -/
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

/-- Bridge: right definition induces shared fiber shadow. -/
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

/-- Corollary: no uniform reconstruction of the carrier. -/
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
  let h2 : FibrationArtifact (F.toProjectedSystem IsRightDef) (F.proj s₁) :=
    { carrier := s₂,
      valid := by rw [← hSwap]; exact (hInv s₁).mp h1,
      projectsTo := hFib.symm }
  have hEq : s₂ = s₁ := hAll h2
  exact hNe hEq.symm

/-- Theorem 5: non-effective constant is trivially inhabited. -/
theorem non_effective_constant_trivially_inhabited (H_cand R_rad : Nat) :
    ∃ C : Nat, H_cand ≤ C + R_rad := by
  exact ⟨H_cand, Nat.le_add_right H_cand R_rad⟩

/-- Self-contained uncoupled interface. -/
def UncoupledConstantInterface (H_cand R_rad : Nat) : Prop :=
  ∃ C : Nat, H_cand ≤ C + R_rad

theorem non_effective_constant_is_uncoupled (H_cand R_rad : Nat) :
    UncoupledConstantInterface H_cand R_rad :=
  non_effective_constant_trivially_inhabited H_cand R_rad

end MetaCodex.Paradox
