import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Dimension.Finrank

open scoped BigOperators InnerProductSpace

namespace MetaCodex.Abstractions

variable {n : ℕ}

/-- Ambient Euclidean space ℝⁿ equipped with the standard L² inner product. -/
abbrev AmbientSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The extrinsic second-moment (frame) operator M_amb = ∑_{x ∈ X} |x⟩⟨x| on ℝⁿ. -/
noncomputable def momentOperator (X : Finset (AmbientSpace n)) :
    AmbientSpace n →ₗ[ℝ] AmbientSpace n :=
  ∑ x ∈ X, ContinuousLinearMap.toLinearMap (innerSL ℝ x).smulRight x

/-- The intrinsic linear span V_X = span(X) ⊆ ℝⁿ inhabited by the point set. -/
noncomputable def intrinsicSpan (X : Finset (AmbientSpace n)) :
    Submodule ℝ (AmbientSpace n) :=
  Submodule.span ℝ (X : Set (AmbientSpace n))

/-- The true geometric dimension k = dim(span(X)) of the configuration's support. -/
noncomputable def intrinsicDim (X : Finset (AmbientSpace n)) : ℕ :=
  Module.finrank ℝ (intrinsicSpan X)

/-- Orthogonal projector P_{V_X} : ℝⁿ →ₗ[ℝ] ℝⁿ onto the intrinsic span of X. -/
noncomputable def intrinsicProjector (X : Finset (AmbientSpace n)) :
    AmbientSpace n →ₗ[ℝ] AmbientSpace n :=
  (intrinsicSpan X).subtypeL.comp (orthogonalProjection (intrinsicSpan X)) |>.toLinearMap

/-- Core Invariant (Projector-Normalized Subspace Isotropy):
    Unifies tight frames, positive-definite lower-rank lattice shells, and
    equatorial spherical designs into a single identity: M_amb = c • P_{V_X}. -/
def IsSubspaceIsotropic (X : Finset (AmbientSpace n)) (c : ℝ) : Prop :=
  c > 0 ∧ momentOperator X = c • intrinsicProjector X

/-- Extrinsic Ambient Isotropy:
    Requires M_amb = c • I_n across the entire container space ℝⁿ,
    conflating geometric isotropy with ambient rank saturation (k = n). -/
def IsAmbientIsotropic (X : Finset (AmbientSpace n)) (c : ℝ) : Prop :=
  c > 0 ∧ momentOperator X = c • LinearMap.id

/-- Intrinsic Spherical 2-Design on the spanned sub-sphere S^{k-1}(r) ⊂ V_X. -/
def IsIntrinsicSpherical2Design (X : Finset (AmbientSpace n)) (r : ℝ) : Prop :=
  X.Nonempty ∧
  r > 0 ∧
  (∀ x ∈ X, ‖x‖ = r) ∧
  (∑ x ∈ X, x = 0) ∧
  ∃ c : ℝ, IsSubspaceIsotropic X c

/-- Extrinsic Spherical 2-Design on the full ambient sphere S^{n-1}(r) ⊂ ℝⁿ. -/
def IsExtrinsicSpherical2Design (X : Finset (AmbientSpace n)) (r : ℝ) : Prop :=
  X.Nonempty ∧
  r > 0 ∧
  (∀ x ∈ X, ‖x‖ = r) ∧
  (∑ x ∈ X, x = 0) ∧
  ∃ c : ℝ, IsAmbientIsotropic X c

/-- Lemma 1 (Automatic Kernel Annihilation):
    The moment operator vanishes identically on the orthogonal complement V_Xᗮ.
    Normal coordinates carry zero energy and do not constitute geometric anisotropy. -/
lemma momentOperator_eq_zero_on_orthogonal
    (X : Finset (AmbientSpace n)) {w : AmbientSpace n}
    (hw : w ∈ (intrinsicSpan X)ᗮ) :
    momentOperator X w = 0 := by
  unfold momentOperator
  rw [LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have hx_span : x ∈ intrinsicSpan X := Submodule.subset_span hx
  have h_orth : ⟪x, w⟫_ℝ = 0 := (Submodule.mem_orthogonal' (intrinsicSpan X) w).mp hw x hx_span
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply, h_orth]

/-- Lemma 2 (Range Containment):
    The image of the moment operator lies strictly within V_X = span(X). -/
lemma momentOperator_mem_intrinsicSpan
    (X : Finset (AmbientSpace n)) (v : AmbientSpace n) :
    momentOperator X v ∈ intrinsicSpan X := by
  unfold momentOperator
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ (fun x hx =>
    Submodule.smul_mem _ _ (Submodule.subset_span hx))

/-- Theorem 1 (Isotropy Decomposition Theorem):
    Ambient isotropy (M_amb = c • I_n) holds if and only if the configuration is
    intrinsically isotropic on its span (M_amb = c • P_{V_X}) AND saturates the
    ambient dimension (dim span(X) = n). -/
theorem ambientIsotropic_iff_subspaceIsotropic_and_full_rank
    (X : Finset (AmbientSpace n)) (c : ℝ) :
    IsAmbientIsotropic X c ↔
      IsSubspaceIsotropic X c ∧ intrinsicDim X = n := by
  constructor
  · rintro ⟨hc, hamb⟩
    have hspan_top : intrinsicSpan X = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : momentOperator X v = c • v := congr_fun (congr_arg DFunLike.coe hamb) v
      have hmem : c • v ∈ intrinsicSpan X := hv ▸ momentOperator_mem_intrinsicSpan X v
      have hscale : c⁻¹ • (c • v) ∈ intrinsicSpan X := Submodule.smul_mem _ c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hscale
    have hproj_id : intrinsicProjector X = LinearMap.id := by
      ext v
      have hv : v ∈ intrinsicSpan X := hspan_top ▸ Submodule.mem_top
      simp [intrinsicProjector, orthogonalProjection_eq_self_iff.mpr hv]
    refine ⟨⟨hc, ?_⟩, ?_⟩
    · rw [hproj_id, hamb]
    · unfold intrinsicDim
      rw [hspan_top, finrank_top, Module.finrank_euclideanSpace_fin]
  · rintro ⟨⟨hc, hsub⟩, hdim⟩
    have hspan_top : intrinsicSpan X = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hdim, Module.finrank_euclideanSpace_fin]
    have hproj_id : intrinsicProjector X = LinearMap.id := by
      ext v
      have hv : v ∈ intrinsicSpan X := hspan_top ▸ Submodule.mem_top
      simp [intrinsicProjector, orthogonalProjection_eq_self_iff.mpr hv]
    refine ⟨hc, ?_⟩
    rw [hsub, hproj_id]

/-- Theorem 2 (Spherical 2-Design Factorization):
    An extrinsic spherical 2-design on S^{n-1} is an intrinsic spherical 2-design on
    S^{k-1} paired with an extrinsic rank-saturation constraint (k = n). -/
theorem extrinsicDesign_iff_intrinsicDesign_and_full_rank
    (X : Finset (AmbientSpace n)) (r : ℝ) :
    IsExtrinsicSpherical2Design X r ↔
      IsIntrinsicSpherical2Design X r ∧ intrinsicDim X = n := by
  unfold IsExtrinsicSpherical2Design IsIntrinsicSpherical2Design
  constructor
  · rintro ⟨hne, hr, hrad, hmean, c, hc_amb⟩
    rcases (ambientIsotropic_iff_subspaceIsotropic_and_full_rank X c).mp hc_amb with ⟨hc_sub, hdim⟩
    exact ⟨⟨hne, hr, hrad, hmean, c, hc_sub⟩, hdim⟩
  · rintro ⟨⟨hne, hr, hrad, hmean, c, hc_sub⟩, hdim⟩
    have hc_amb := (ambientIsotropic_iff_subspaceIsotropic_and_full_rank X c).mpr ⟨hc_sub, hdim⟩
    exact ⟨hne, hr, hrad, hmean, c, hc_amb⟩

/-- Corollary (Elimination of the Equatorial / Lower-Rank Degeneracy Fallacy):
    Any valid k-dimensional spherical 2-design embedded in ℝⁿ (k < n) fails the
    extrinsic ambient moment check solely due to dimensional drop, without losing
    intrinsic spherical isotropy. -/
theorem equatorial_embedding_fails_ambient_only_by_rank
    (X : Finset (AmbientSpace n)) (r : ℝ)
    (h_int : IsIntrinsicSpherical2Design X r)
    (h_drop : intrinsicDim X < n) :
    ¬ IsExtrinsicSpherical2Design X r := by
  intro h_ext
  have h_full := (extrinsicDesign_iff_intrinsicDesign_and_full_rank X r).mp h_ext |>.2
  omega

end MetaCodex.Abstractions
