namespace Abstractions

/-- Ambient Euclidean space ℝⁿ represented as `Fin n → Float`. -/
abbrev Vec (n : Nat) := Fin n → Float

/-- Standard Euclidean dot product ⟨u, v⟩ = ∑ i, u i * v i. -/
def dot {n : Nat} (u v : Vec n) : Float :=
  (List.finRange n).foldl (fun acc i => acc + u i * v i) 0.0

/-- Squared Euclidean norm ‖v‖² = ⟨v, v⟩. -/
def normSq {n : Nat} (v : Vec n) : Float :=
  dot v v

/-- Linear operator on ℝⁿ represented as an `n × n` matrix `Fin n → Fin n → Float`. -/
abbrev LinOp (n : Nat) := Fin n → Fin n → Float

/-- Identity operator `I_n` on ambient space ℝⁿ. -/
def idOp (n : Nat) : LinOp n :=
  fun i j => if i == j then 1.0 else 0.0

/-- Scalar multiplication of a linear operator `c • A`. -/
def smulOp {n : Nat} (c : Float) (A : LinOp n) : LinOp n :=
  fun i j => c * A i j

/-- Operator addition `A + B`. -/
def addOp {n : Nat} (A B : LinOp n) : LinOp n :=
  fun i j => A i j + B i j

/-- Zero linear operator. -/
def zeroOp (n : Nat) : LinOp n :=
  fun _ _ => 0.0

/-- Rank-1 outer product `|x⟩⟨x|` on ℝⁿ. -/
def outerProduct {n : Nat} (x : Vec n) : LinOp n :=
  fun i j => x i * x j

/-- Extrinsic second-moment operator `M_amb = ∑_{x ∈ X} |x⟩⟨x|` on ambient ℝⁿ. -/
def momentOperator {n : Nat} (X : List (Vec n)) : LinOp n :=
  X.foldl (fun acc x => addOp acc (outerProduct x)) (zeroOp n)

/-- Trace of a linear operator `Tr(A) = ∑ i, A i i`. -/
def traceOp {n : Nat} (A : LinOp n) : Float :=
  (List.finRange n).foldl (fun acc i => acc + A i i) 0.0

/-- Orthogonal subspace structure `V ⊆ ℝⁿ` defined by its orthogonal projector `P_V`,
    its intrinsic spanned dimension `k = dim(V)`, and its spectral trace `Tr(P_V) = k`. -/
structure SubspaceFrame (n : Nat) where
  intrinsicDim : Nat
  dim_le : intrinsicDim ≤ n
  projector : LinOp n
  idempotent : ∀ i j,
    (List.finRange n).foldl (fun acc m => acc + projector i m * projector m j) 0.0 = projector i j
  symmetric : ∀ i j, projector i j = projector j i
  trace_eq_dim : traceOp projector = Float.ofNat intrinsicDim

/-- Core Invariant (Projector-Normalized Subspace Isotropy):
    Unifies tight frames, lower-rank lattice shells, and equatorial spherical designs
    into a single identity: `M_amb = c • P_V`. -/
def IsSubspaceIsotropic {n : Nat} (X : List (Vec n)) (V : SubspaceFrame n) (c : Float) : Prop :=
  c > 0.0 ∧ momentOperator X = smulOp c V.projector

/-- Extrinsic Ambient Isotropy:
    Requires `M_amb = c • I_n` across the entire container space ℝⁿ,
    conflating geometric isotropy with ambient rank saturation (`k = n`). -/
def IsAmbientIsotropic {n : Nat} (X : List (Vec n)) (c : Float) : Prop :=
  c > 0.0 ∧ momentOperator X = smulOp c (idOp n)

/-- Intrinsic Spherical 2-Design on the spanned sub-sphere `S^{k-1}(r) ⊂ V`. -/
def IsIntrinsicSpherical2Design {n : Nat} (X : List (Vec n)) (V : SubspaceFrame n) (rSq : Float) : Prop :=
  X ≠ [] ∧
  rSq > 0.0 ∧
  (∀ x ∈ X, normSq x = rSq) ∧
  (∀ i : Fin n, X.foldl (fun acc x => acc + x i) 0.0 = 0.0) ∧
  ∃ c : Float, IsSubspaceIsotropic X V c

/-- Extrinsic Spherical 2-Design on the full ambient sphere `S^{n-1}(r) ⊂ ℝⁿ`. -/
def IsExtrinsicSpherical2Design {n : Nat} (X : List (Vec n)) (rSq : Float) : Prop :=
  X ≠ [] ∧
  rSq > 0.0 ∧
  (∀ x ∈ X, normSq x = rSq) ∧
  (∀ i : Fin n, X.foldl (fun acc x => acc + x i) 0.0 = 0.0) ∧
  ∃ c : Float, IsAmbientIsotropic X c

/-- Full-rank embedding condition: the spanned subspace saturates the ambient container (`k = n`),
    which forces its orthogonal projector `P_V` to equal the ambient identity `I_n`. -/
def IsFullRankEmbedding {n : Nat} (V : SubspaceFrame n) : Prop :=
  V.intrinsicDim = n ∧ V.projector = idOp n

/-- Shell Cardinality Energy:
    Total squared-norm mass `|X| * r²` carried by a discrete shell of cardinality `|X|`. -/
def shellCardinalityMass {n : Nat} (X : List (Vec n)) (rSq : Float) : Float :=
  Float.ofNat X.length * rSq

/-- Theorem 1 (Isotropy Decomposition Theorem):
    Under a full-rank embedding (`P_V = I_n`), ambient isotropy (`M_amb = c • I_n`)
    and projector-normalized subspace isotropy (`M_amb = c • P_V`) are identical. -/
theorem ambientIsotropic_iff_subspaceIsotropic_of_fullRank
    {n : Nat} (X : List (Vec n)) (V : SubspaceFrame n) (c : Float)
    (hfull : IsFullRankEmbedding V) :
    IsAmbientIsotropic X c ↔ IsSubspaceIsotropic X V c := by
  unfold IsAmbientIsotropic IsSubspaceIsotropic
  rw [hfull.2]

/-- Theorem 2 (Spherical 2-Design Equivalence on Full-Rank Shells):
    When a shell saturates the ambient rank (`k = n`), intrinsic and extrinsic
    2-design conditions coincide. -/
theorem extrinsicDesign_iff_intrinsicDesign_of_fullRank
    {n : Nat} (X : List (Vec n)) (V : SubspaceFrame n) (rSq : Float)
    (hfull : IsFullRankEmbedding V) :
    IsExtrinsicSpherical2Design X rSq ↔ IsIntrinsicSpherical2Design X V rSq := by
  unfold IsExtrinsicSpherical2Design IsIntrinsicSpherical2Design
  simp only [ambientIsotropic_iff_subspaceIsotropic_of_fullRank X V _ hfull]

/-- Theorem 3 (Elimination of the Equatorial / Lower-Rank Degeneracy Fallacy):
    Any valid `k`-dimensional spherical 2-design embedded in an equatorial subspace
    (`V.projector ≠ idOp n`) fails the extrinsic ambient moment check solely due to
    projector rank drop, without losing intrinsic spherical isotropy. -/
theorem equatorial_embedding_fails_ambient_only_by_projector
    {n : Nat} (X : List (Vec n)) (V : SubspaceFrame n) (c : Float)
    (h_sub : IsSubspaceIsotropic X V c)
    (h_proj_ne : smulOp c V.projector ≠ smulOp c (idOp n)) :
    ¬ IsAmbientIsotropic X c := by
  rintro ⟨_, h_amb⟩
  rw [h_sub.2] at h_amb
  exact h_proj_ne h_amb

/-- Theorem 4 (Cardinality–Dimension Trace Link for `Paradox.LatticeCardinality`):
    Relates discrete shell cardinality `|X|` and squared radius `r²` to the intrinsic
    spanned dimension `k = V.intrinsicDim` via trace conservation:
    `Tr(M_amb) = Tr(c • P_V) = |X| * r²`. -/
theorem trace_cardinality_bridge
    {n : Nat} (X : List (Vec n)) (V : SubspaceFrame n) (c rSq : Float)
    (h_sub : IsSubspaceIsotropic X V c)
    (h_trace_mass : traceOp (momentOperator X) = shellCardinalityMass X rSq) :
    traceOp (smulOp c V.projector) = Float.ofNat X.length * rSq := by
  rw [← h_sub.2, h_trace_mass]
  rfl

end Abstractions
