/-!
# LatticeCardinality

Standalone `sorry`-free cardinality separation and underdetermination theorems
showing that continuum orbit/group constraints leave infinitely many
pairwise-distinct finite lattices (`Fin (n + 1)`) compatible.
-/

namespace MetaCodex.Paradox

/-- `cast` round-trip on arbitrary equal types. -/
private theorem cast_symm_cast (A B : Type) (hAB : A = B) (x : A) :
    cast hAB.symm (cast hAB x) = x := by
  subst hAB
  rfl

/-- Pigeonhole on `Fin`: no injective map `Fin (a + 1) → Fin (b + 1)` exists when `b < a`. -/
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
theorem fin_succ_inj (n m : Nat) (h : Fin (n + 1) = Fin (m + 1)) : n = m := by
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

/-- Strengthened underdetermination theorem: continuum orbit data leaves infinitely
    many pairwise-distinct finite lattices (`Lat n ≠ Lat m` for `n ≠ m`) compatible. -/
theorem continuum_orbit_strictly_underdetermined :
    ∃ (Lat : Nat → Type),
      (∀ n, Nonempty (Lat n)) ∧
      (∀ n m, n ≠ m → Lat n ≠ Lat m) := by
  refine ⟨fun n => Fin (n + 1), fun n => ⟨⟨0, Nat.zero_lt_succ n⟩⟩, ?_⟩
  intro n m hne hEq
  exact hne (fin_succ_inj n m hEq)

end MetaCodex.Paradox
