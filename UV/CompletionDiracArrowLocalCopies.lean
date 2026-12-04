import UV.CompletionDiracArrowGaussian

/-! The listed local copies of the induced Dirac curvature.

All row, column, derivative, and sampled fields are linear images of the
same three owners. The mass and derivative spin matrices are fixed. Each
scalar normal-matrix entry, including its boundary minus sign, lies on
the connecting arrow. The sampled photon copy uses the literal `C` and
`Cᴴ` images and puts `A_mu` on that connecting arrow. Its endpoint spin
matrix is `i e gamma5 gamma_mu`.

The normal matrix remains the stipulated photon-independent regulator.
The equality below holds for every such scalar matrix, hence for its
on-site and nearest-neighbor decomposition. It does not replace the
normal readout limit by a claimed exact finite-mesh Poisson transfer.
-/

noncomputable section
open Matrix
open scoped BigOperators ComplexConjugate

namespace UV.DiracArrow

section LinearCopies

variable {M I J K T : Type*} [AddCommGroup M] [Module ℂ M]
    [Fintype I] [Fintype J] [Fintype K] [Fintype T]

/-- A rectangular bilinear evaluated on literal degree-one images in
one exterior algebra. -/
def mixedBilinear (D : Matrix I J ℂ) (ζ : I → M) (ξ : J → M) : Grassmann M :=
  ∑ i, ∑ j, D i j • (ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ j))

private theorem sum_three_rotate {A : Type*} [AddCommMonoid A] (f : I → J → K → A) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum_three_reverse {A : Type*} [AddCommMonoid A] (f : I → J → K → A) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, f i j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem mixed_bilinear_add (D E : Matrix I J ℂ) (ζ : I → M) (ξ : J → M) :
    mixedBilinear (D + E) ζ ξ = mixedBilinear D ζ ξ + mixedBilinear E ζ ξ := by
  simp only [mixedBilinear, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem mixed_bilinear_sum (D : T → Matrix I J ℂ) (ζ : I → M) (ξ : J → M) :
    mixedBilinear (∑ t, D t) ζ ξ = ∑ t, mixedBilinear (D t) ζ ξ := by
  simp only [mixedBilinear, Matrix.sum_apply, Finset.sum_smul]
  exact sum_three_rotate (fun (i : I) (j : J) (t : T) => D t i j • (ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ j)))

theorem mixed_bilinear_right_mul (D : Matrix I J ℂ) (C : Matrix J K ℂ)
    (ζ : I → M) (ξ : K → M) :
    mixedBilinear (D * C) ζ ξ = mixedBilinear D ζ (fun j => ∑ k, C j k • ξ k) := by
  simp only [mixedBilinear, Matrix.mul_apply, Finset.sum_smul, map_sum, map_smul,
    Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem mixed_bilinear_left_mul (C : Matrix I J ℂ) (D : Matrix J K ℂ)
    (ζ : I → M) (ξ : K → M) :
    mixedBilinear (C * D) ζ ξ = mixedBilinear D (fun j => ∑ i, C i j • ζ i) ξ := by
  simp only [mixedBilinear, Matrix.mul_apply, Finset.sum_smul, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
  rw [sum_three_reverse]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (C i j) (D j k)]

/-- The sampled row uses the conjugate coefficients of exactly the
same map as the sampled column. No new sampled-field owner is added. -/
theorem mixed_bilinear_readout (C : Matrix I J ℂ) (D : Matrix I I ℂ)
    (ζ ξ : J → M) :
    mixedBilinear (Cᴴ * D * C) ζ ξ =
      mixedBilinear D (fun i => ∑ j, star (C i j) • ζ j)
        (fun i => ∑ j, C i j • ξ j) := by
  rw [mixed_bilinear_right_mul, mixed_bilinear_left_mul]
  rfl

/-- The connecting scalar is an actual even coefficient of `B1`.
The endpoint matrix belongs to `B3`, with the common selected pairing. -/
def scalarArrowCopy {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : ℂ) (V : Matrix σ σ ℂ) (ζ ξ : σ → M) : Grassmann M :=
  curvatureDensity (c • (1 : Matrix σ σ ℂ)) V ζ ξ

theorem scalar_arrow_copy_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : ℂ) (V : Matrix σ σ ℂ) (ζ ξ : σ → M) :
    scalarArrowCopy c V ζ ξ = mixedBilinear (c • V) ζ ξ := by
  rw [scalarArrowCopy, curvature_density_eq_bilinear]
  simp only [bilinear, Matrix.mul_smul, Matrix.mul_one, mixedBilinear]

theorem scalar_arrow_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    (V : Matrix σ σ ℂ) (ζ ξ : σ → M) :
    scalarArrowCopy 1 V ζ ξ = mixedBilinear V ζ ξ := by
  rw [scalar_arrow_copy_eq, one_smul]

/-- Moving a scalar to a derivative column preserves the same literal
curvature polynomial. This is the finite Fourier form of a jet image. -/
theorem scalar_arrow_column {σ : Type*} [Fintype σ] [DecidableEq σ]
    (c : ℂ) (V : Matrix σ σ ℂ) (ζ ξ : σ → M) :
    scalarArrowCopy 1 V ζ (fun b => c • ξ b) = scalarArrowCopy c V ζ ξ := by
  simp only [scalar_arrow_copy_eq, mixedBilinear,
    map_smul, mul_smul_comm, smul_smul, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [one_mul, mul_comm (V a b) c]

def spinTensor (A : Matrix I J ℂ) (V : UV.DiracMatrix) :
    Matrix (Fin 4 × I) (Fin 4 × J) ℂ :=
  fun i j => A i.2 j.2 * V i.1 j.1

theorem mixed_bilinear_spin_tensor (A : Matrix I J ℂ) (V : UV.DiracMatrix)
    (ζ : Fin 4 × I → M) (ξ : Fin 4 × J → M) :
    mixedBilinear (spinTensor A V) ζ ξ =
      ∑ i, ∑ j, scalarArrowCopy (A i j) V (fun a => ζ (a, i)) (fun b => ξ (b, j)) := by
  simp only [mixedBilinear, spinTensor, Fintype.sum_prod_type, scalar_arrow_copy_eq,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ a, ∑ j, ∑ b, (A i j * V a b) •
        (ExteriorAlgebra.ι ℂ (ζ (a, i)) * ExteriorAlgebra.ι ℂ (ξ (b, j))) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem mixed_bilinear_blockDiagonal [DecidableEq I] (D : I → UV.DiracMatrix)
    (ζ ξ : Fin 4 × I → M) :
    mixedBilinear (Matrix.blockDiagonal D) ζ ξ =
      ∑ i, mixedBilinear (D i) (fun a => ζ (a, i)) (fun b => ξ (b, i)) := by
  classical
  simp only [mixedBilinear, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]

theorem mixed_bilinear_reindex [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (D : Matrix J J ℂ) (ζ ξ : J → M) :
    mixedBilinear (D.submatrix e e) (ζ ∘ e) (ξ ∘ e) = mixedBilinear D ζ ξ := by
  simp only [mixedBilinear, Matrix.submatrix_apply, Function.comp_def]
  let F := fun (i j : J) => D i j • (ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ j))
  calc
    _ = ∑ i : I, ∑ j : J, F (e i) j := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (F (e i))
    _ = _ := e.sum_comp (fun i => ∑ j, F i j)

end LinearCopies

theorem owner_real_part_add (O : Type*) (a b : OwnerAlgebra O) :
    ownerRealPart O (a + b) = ownerRealPart O a + ownerRealPart O b := by
  simp only [ownerRealPart, owner_adjoint_add, smul_add]
  abel

end UV.DiracArrow

namespace UV.ExpandedFredholm

open DiracArrow

private theorem gamma5_diagonal_sign :
    diracGamma5 = Matrix.diagonal DiracArrow.chiralitySign := by
  rw [dirac_gamma5_diagonal]
  congr 1
  funext a
  simp only [DiracArrow.chiralitySign, dirac_gamma5_diagonal, Matrix.diagonal_apply_eq]

section ScalarImages

variable {I J M : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [AddCommGroup M] [Module ℂ M]

omit [Fintype J] [DecidableEq J] in
theorem scalar_spin_gamma_tensor (A : Matrix I J ℂ) :
    scalarSpinGamma I * scalarSpinMatrix A = spinTensor A diracGamma5 := by
  ext i j
  rw [scalarSpinGamma, Matrix.diagonal_mul, gamma5_diagonal_sign]
  by_cases h : i.1 = j.1
  · simp only [scalarSpinMatrix, spinTensor, Matrix.diagonal_apply, h, if_true]
    exact mul_comm _ _
  · simp only [scalarSpinMatrix, spinTensor, Matrix.diagonal_apply, h, if_false,
      mul_zero]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem scalar_spin_matrix_neg (A : Matrix I J ℂ) :
    scalarSpinMatrix (-A) = -scalarSpinMatrix A := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [scalarSpinMatrix, h]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem scalar_spin_readout_column (C : Matrix I J ℂ) (ξ : Fin 4 × J → M) :
    (fun i : Fin 4 × I => ∑ j : Fin 4 × J, scalarSpinMatrix C i j • ξ j) =
      fun i => ∑ j : J, C i.2 j • ξ (i.1, j) := by
  funext i
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [scalarSpinMatrix, if_true]
  · intro a _ ha
    simp only [scalarSpinMatrix, if_neg (Ne.symm ha), zero_smul, Finset.sum_const_zero]
  · simp

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem scalar_spin_readout_row (C : Matrix I J ℂ) (ζ : Fin 4 × J → M) :
    (fun i : Fin 4 × I => ∑ j : Fin 4 × J, star (scalarSpinMatrix C i j) • ζ j) =
      fun i => ∑ j : J, star (C i.2 j) • ζ (i.1, j) := by
  funext i
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · simp only [scalarSpinMatrix, if_true]
  · intro a _ ha
    simp only [scalarSpinMatrix, if_neg (Ne.symm ha), star_zero, zero_smul,
      Finset.sum_const_zero]
  · simp

omit [DecidableEq J] in
theorem scalar_spin_bilinear_copies (A : Matrix I J ℂ)
    (ζ : Fin 4 × I → M) (ξ : Fin 4 × J → M) :
    mixedBilinear (scalarSpinGamma I * scalarSpinMatrix A) ζ ξ =
      ∑ i, ∑ j, scalarArrowCopy (A i j) diracGamma5
        (fun a => ζ (a, i)) (fun b => ξ (b, j)) := by
  rw [scalar_spin_gamma_tensor, mixed_bilinear_spin_tensor]

end ScalarImages

section PhysicalImages

variable {n : Type*} [Fintype n] [DecidableEq n]

def maxwellPsiBar (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (i : MaxwellParentIndex s) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.barVector _ (Sum.inl i.2, i.1)

def maxwellPsiColumn (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (i : MaxwellParentIndex s) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.columnVector _ (Sum.inl i.2, i.1)

def maxwellChiBar (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (i : Fin 4 × n) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.barVector _ (Sum.inr (Sum.inl i.2), i.1)

def maxwellChiColumn (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (i : Fin 4 × n) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.columnVector _ (Sum.inr (Sum.inl i.2), i.1)

def maxwellLambdaBar (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (i : Fin 4 × n) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.barVector _ (Sum.inr (Sum.inr i.2), i.1)

def maxwellLambdaColumn (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (i : Fin 4 × n) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.columnVector _ (Sum.inr (Sum.inr i.2), i.1)

/-- The derivative is the Fourier image of the same retained owner,
not an additional integration variable. -/
def maxwellPsiDerivative (s : Finset MaxwellMomentum) (n : Type*) [DecidableEq n]
    (μ : Fin 4) (i : MaxwellParentIndex s) :
    DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  (Complex.I * (maxwellMomentum i.2.val μ : ℂ)) • maxwellPsiColumn s n i

/-- The two sampled fields use the same readout matrix and its dual. -/
def maxwellSampledChiBar (s : Finset MaxwellMomentum) (C : Matrix s n ℂ)
    (i : MaxwellParentIndex s) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  ∑ j : n, star (C i.2 j) • maxwellChiBar s n (i.1, j)

def maxwellSampledChiColumn (s : Finset MaxwellMomentum) (C : Matrix s n ℂ)
    (i : MaxwellParentIndex s) : DiracArrow.OwnerVector (MaxwellArrowCarrier s n × Fin 4) :=
  ∑ j : n, C i.2 j • maxwellChiColumn s n (i.1, j)

def maxwellMassCopies (m : ℝ) (s : Finset MaxwellMomentum) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  ∑ k : s, scalarArrowCopy 1 ((m : ℂ) • diracGamma5)
    (fun a => maxwellPsiBar s n (a, k)) (fun b => maxwellPsiColumn s n (b, k))

def maxwellDerivativeCopies (s : Finset MaxwellMomentum) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  ∑ k : s, ∑ μ : Fin 4, scalarArrowCopy 1 (diracGamma5 * euclideanGamma μ)
    (fun a => maxwellPsiBar s n (a, k)) (fun b => maxwellPsiDerivative s n μ (b, k))

def maxwellConstraintCopies (s : Finset MaxwellMomentum) (H : Matrix n n ℂ) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  (∑ i : n, ∑ j : n, scalarArrowCopy (H i j) diracGamma5
    (fun a => maxwellLambdaBar s n (a, i)) (fun b => maxwellChiColumn s n (b, j))) +
  (∑ i : n, ∑ j : n, scalarArrowCopy (star (H j i)) diracGamma5
    (fun a => maxwellChiBar s n (a, i)) (fun b => maxwellLambdaColumn s n (b, j)))

def maxwellBoundaryCopies (s : Finset MaxwellMomentum) (J : Matrix n s ℂ) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  (∑ i : n, ∑ k : s, scalarArrowCopy (-J i k) diracGamma5
    (fun a => maxwellLambdaBar s n (a, i)) (fun b => maxwellPsiColumn s n (b, k))) +
  (∑ k : s, ∑ i : n, scalarArrowCopy (-star (J i k)) diracGamma5
    (fun a => maxwellPsiBar s n (a, k)) (fun b => maxwellLambdaColumn s n (b, i)))

/-- This is the actual sampled photon copy. Its only field-dependent
even scalar is on the connecting arrow; its spin endpoint is fixed for
each polarization and charge. -/
def maxwellPhotonCopies (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ) (C : Matrix s n ℂ) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  ∑ μ : Fin 4, ∑ k : s, ∑ l : s,
    scalarArrowCopy (maxwellTransverseCoefficientMap L (k.val - l.val) μ x)
      ((Complex.I * (e : ℂ)) • (diracGamma5 * euclideanGamma μ))
      (fun a => maxwellSampledChiBar s C (a, k))
      (fun b => maxwellSampledChiColumn s C (b, l))

def maxwellLocalArrowSum (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  maxwellMassCopies m s + maxwellDerivativeCopies s + maxwellConstraintCopies s H +
    maxwellBoundaryCopies s J + maxwellPhotonCopies L x s e C

def maxwellLocalArrowCurvature (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    DiracArrow.OwnerAlgebra (MaxwellArrowCarrier s n × Fin 4) :=
  DiracArrow.ownerRealPart _ (maxwellLocalArrowSum m L x s e H J C)

end PhysicalImages

section CopyEvaluation

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
theorem maxwell_mass_derivative_copies_eq (m : ℝ) (s : Finset MaxwellMomentum) :
    maxwellMassCopies (n := n) m s + maxwellDerivativeCopies (n := n) s =
      mixedBilinear (maxwellParentGamma5 s * maxwellParentFree m s)
        (maxwellPsiBar s n) (maxwellPsiColumn s n) := by
  rw [maxwellParentGamma5, maxwellParentFree, ← Matrix.blockDiagonal_mul,
    mixed_bilinear_blockDiagonal]
  unfold maxwellMassCopies maxwellDerivativeCopies
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hf : diracGamma5 * freeDiracSymbol m (maxwellMomentum k.val) =
      (m : ℂ) • diracGamma5 + ∑ μ : Fin 4,
        (Complex.I * (maxwellMomentum k.val μ : ℂ)) • (diracGamma5 * euclideanGamma μ) := by
    simp only [freeDiracSymbol, diracSlash, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_sum, Finset.smul_sum, smul_smul]
    exact add_comm _ _
  rw [hf, mixed_bilinear_add, mixed_bilinear_sum]
  simp only [maxwellPsiDerivative, scalar_arrow_copy_eq, one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  simpa only [scalar_arrow_copy_eq, one_smul] using
    (scalar_arrow_column (Complex.I * (maxwellMomentum k.val μ : ℂ))
      (diracGamma5 * euclideanGamma μ)
      (fun a => maxwellPsiBar s n (a, k)) (fun b => maxwellPsiColumn s n (b, k)))

theorem maxwell_constraint_copies_eq (s : Finset MaxwellMomentum) (H : Matrix n n ℂ) :
    maxwellConstraintCopies s H =
      mixedBilinear (scalarSpinGamma n * scalarSpinMatrix H)
        (maxwellLambdaBar s n) (maxwellChiColumn s n) +
      mixedBilinear (scalarSpinGamma n * (scalarSpinMatrix H)ᴴ)
        (maxwellChiBar s n) (maxwellLambdaColumn s n) := by
  rw [scalar_spin_matrix_adjoint]
  simp only [scalar_spin_bilinear_copies, maxwellConstraintCopies, Matrix.conjTranspose_apply]

theorem maxwell_boundary_copies_eq (s : Finset MaxwellMomentum) (J : Matrix n s ℂ) :
    maxwellBoundaryCopies s J =
      mixedBilinear (-(scalarSpinGamma n * scalarSpinMatrix J))
        (maxwellLambdaBar s n) (maxwellPsiColumn s n) +
      mixedBilinear (-(maxwellParentGamma5 s * (scalarSpinMatrix J)ᴴ))
        (maxwellPsiBar s n) (maxwellLambdaColumn s n) := by
  have hG : maxwellParentGamma5 s = scalarSpinGamma s := maxwell_parent_gamma5_diagonal s
  rw [hG, scalar_spin_matrix_adjoint, ← Matrix.mul_neg, ← Matrix.mul_neg,
    ← scalar_spin_matrix_neg, ← scalar_spin_matrix_neg]
  simp only [scalar_spin_bilinear_copies, maxwellBoundaryCopies,
    Matrix.neg_apply, Matrix.conjTranspose_apply]

theorem maxwell_weighted_photon_tensor (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ) :
    maxwellParentGamma5 s * ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) =
      ∑ μ : Fin 4, spinTensor
        (fun k l : s => maxwellTransverseCoefficientMap L (k.val - l.val) μ x)
        ((Complex.I * (e : ℂ)) • (diracGamma5 * euclideanGamma μ)) := by
  ext i j
  simp only [maxwell_parent_gamma5_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, maxwellParentPhoton,
    Finset.mul_sum, Matrix.sum_apply, spinTensor, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro μ _
  rw [gamma5_diagonal_sign, Matrix.diagonal_mul]
  ring

theorem maxwell_photon_copies_eq (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ) (C : Matrix s n ℂ) :
    maxwellPhotonCopies L x s e C =
      mixedBilinear
        (scalarSpinGamma n *
          ((scalarSpinMatrix C)ᴴ * ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) *
            scalarSpinMatrix C))
        (maxwellChiBar s n) (maxwellChiColumn s n) := by
  have hG : maxwellParentGamma5 s = scalarSpinGamma s := maxwell_parent_gamma5_diagonal s
  have hC : scalarSpinGamma n * (scalarSpinMatrix C)ᴴ =
      (scalarSpinMatrix C)ᴴ * maxwellParentGamma5 s := by
    rw [scalar_spin_matrix_adjoint, hG]
    exact scalar_spin_matrix_intertwines Cᴴ
  have he : scalarSpinGamma n *
      ((scalarSpinMatrix C)ᴴ * ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) *
        scalarSpinMatrix C) =
      (scalarSpinMatrix C)ᴴ *
        (maxwellParentGamma5 s * ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s)) *
        scalarSpinMatrix C := by
    calc
      _ = (scalarSpinGamma n * (scalarSpinMatrix C)ᴴ) *
          ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) * scalarSpinMatrix C := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hC]; simp only [Matrix.mul_assoc]
  rw [he, mixed_bilinear_readout, scalar_spin_readout_row, scalar_spin_readout_column,
    maxwell_weighted_photon_tensor, mixed_bilinear_sum]
  simp only [mixed_bilinear_spin_tensor, maxwellPhotonCopies,
    maxwellSampledChiBar, maxwellSampledChiColumn]

/-- The two normal nearest-neighbor arrows and the on-site term may
be represented as separate copies with the same pairing. The identity
is exact for their finite-difference weights, including complex duals. -/
theorem maxwell_constraint_copies_add (s : Finset MaxwellMomentum)
    (H K : Matrix n n ℂ) :
    maxwellConstraintCopies s (H + K) =
      maxwellConstraintCopies s H + maxwellConstraintCopies s K := by
  simp only [maxwellConstraintCopies, Matrix.add_apply, star_add,
    scalar_arrow_copy_eq, mixedBilinear, Matrix.smul_apply, smul_eq_mul,
    add_mul, add_smul, Finset.sum_add_distrib]
  abel

theorem maxwell_constraint_neighbor_copies (s : Finset MaxwellMomentum)
    (H₀ Hnext Hprev : Matrix n n ℂ) :
    maxwellConstraintCopies s (H₀ + Hnext + Hprev) =
      maxwellConstraintCopies s H₀ + maxwellConstraintCopies s Hnext +
        maxwellConstraintCopies s Hprev := by
  rw [maxwell_constraint_copies_add, maxwell_constraint_copies_add]

end CopyEvaluation

section GeometricNormalCopies

/-- Positive normal mesh points `a, 2a, ..., (N+2)a`, each with the
same retained spatial Fourier carrier. Spin remains the separate four
components of each owner. -/
abbrev MaxwellNormalMeshIndex (s : Finset MaxwellMomentum) (N : ℕ) := Fin (N + 2) × s

def maxwellNormalMeshOnsite (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    Matrix (MaxwellNormalMeshIndex s N) (MaxwellNormalMeshIndex s N) ℂ :=
  fun i j => if i = j then ((2 / a ^ 2 + ‖maxwellMomentum i.2.val‖ ^ 2 : ℝ) : ℂ) else 0

def maxwellNormalMeshForward (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    Matrix (MaxwellNormalMeshIndex s N) (MaxwellNormalMeshIndex s N) ℂ :=
  fun i j => if i.2 = j.2 ∧ j.1.val = i.1.val + 1 then
    (-(a ^ 2)⁻¹ : ℝ) else 0

def maxwellNormalMeshBackward (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    Matrix (MaxwellNormalMeshIndex s N) (MaxwellNormalMeshIndex s N) ℂ :=
  fun i j => if i.2 = j.2 ∧ i.1.val = j.1.val + 1 then
    ((if i.1.val = N + 1 then -2 * (a ^ 2)⁻¹ else -(a ^ 2)⁻¹ : ℝ) : ℂ) else 0

/-- The centered normal difference plus the positive spatial
Laplacian. The doubled backward coefficient at the last point is the
reflected Neumann endpoint. No coefficient depends on the photon. -/
def maxwellNormalMeshOperator (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    Matrix (MaxwellNormalMeshIndex s N) (MaxwellNormalMeshIndex s N) ℂ :=
  maxwellNormalMeshOnsite s N a + maxwellNormalMeshForward s N a +
    maxwellNormalMeshBackward s N a

/-- The omitted Dirichlet neighbor is the retained owner. Moving its
negative coefficient to the right gives this positive source map. -/
def maxwellNormalMeshBoundary (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    Matrix (MaxwellNormalMeshIndex s N) s ℂ :=
  fun i k => if i.1.val = 0 ∧ i.2 = k then ((a ^ 2)⁻¹ : ℝ) else 0

def maxwellNormalMeshReadout (s : Finset MaxwellMomentum) (N : ℕ) (j : Fin (N + 2)) :
    Matrix s (MaxwellNormalMeshIndex s N) ℂ :=
  fun k i => if i = (j, k) then 1 else 0

theorem maxwell_geometric_normal_copies (s : Finset MaxwellMomentum) (N : ℕ) (a : ℝ) :
    maxwellConstraintCopies s (maxwellNormalMeshOperator s N a) =
      maxwellConstraintCopies s (maxwellNormalMeshOnsite s N a) +
      maxwellConstraintCopies s (maxwellNormalMeshForward s N a) +
      maxwellConstraintCopies s (maxwellNormalMeshBackward s N a) :=
  maxwell_constraint_neighbor_copies s _ _ _

/-- At a mesh readout the sampled column is literally the existing
normal owner coordinate at that layer. -/
theorem maxwell_mesh_readout_column (s : Finset MaxwellMomentum) (N : ℕ)
    (j : Fin (N + 2)) (k : s) (b : Fin 4) :
    maxwellSampledChiColumn s (maxwellNormalMeshReadout s N j) (b, k) =
      maxwellChiColumn s (MaxwellNormalMeshIndex s N) (b, (j, k)) := by
  classical
  simp [maxwellSampledChiColumn, maxwellNormalMeshReadout, ite_smul]

theorem maxwell_mesh_readout_row (s : Finset MaxwellMomentum) (N : ℕ)
    (j : Fin (N + 2)) (k : s) (b : Fin 4) :
    maxwellSampledChiBar s (maxwellNormalMeshReadout s N j) (b, k) =
      maxwellChiBar s (MaxwellNormalMeshIndex s N) (b, (j, k)) := by
  classical
  simp [maxwellSampledChiBar, maxwellNormalMeshReadout, ite_smul]

end GeometricNormalCopies

section ParentAssembly

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem maxwell_weighted_parent_action_blocks (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    DiracArrow.quadraticAction (MaxwellArrowCarrier s n × Fin 4)
        (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
          maxwellArrowParentMatrix m L x s e H J C) =
      mixedBilinear (maxwellParentGamma5 s * maxwellParentFree m s)
        (maxwellPsiBar s n) (maxwellPsiColumn s n) +
      mixedBilinear
        (scalarSpinGamma n *
          ((scalarSpinMatrix C)ᴴ * ((Complex.I * (e : ℂ)) • maxwellParentPhoton L x s) *
            scalarSpinMatrix C))
        (maxwellChiBar s n) (maxwellChiColumn s n) +
      mixedBilinear (scalarSpinGamma n * (scalarSpinMatrix H)ᴴ)
        (maxwellChiBar s n) (maxwellLambdaColumn s n) +
      mixedBilinear (scalarSpinGamma n * scalarSpinMatrix H)
        (maxwellLambdaBar s n) (maxwellChiColumn s n) +
      mixedBilinear (-(maxwellParentGamma5 s * (scalarSpinMatrix J)ᴴ))
        (maxwellPsiBar s n) (maxwellLambdaColumn s n) +
      mixedBilinear (-(scalarSpinGamma n * scalarSpinMatrix J))
        (maxwellLambdaBar s n) (maxwellPsiColumn s n) := by
  let E := maxwellArrowOwnerEquiv s n
  let D := normalOwnerGamma (maxwellParentGamma5 s) (scalarSpinGamma n) *
    maxwellSpinScalarParent m L x s e H J C
  let ζ := Sum.elim (maxwellPsiBar s n)
    (Sum.elim (maxwellChiBar s n) (maxwellLambdaBar s n))
  let ξ := Sum.elim (maxwellPsiColumn s n)
    (Sum.elim (maxwellChiColumn s n) (maxwellLambdaColumn s n))
  have hζ : ζ ∘ E = DiracArrow.barVector (MaxwellArrowCarrier s n × Fin 4) := by
    funext i
    rcases i with ⟨k, a⟩
    rcases k with k | k | k <;> rfl
  have hξ : ξ ∘ E = DiracArrow.columnVector (MaxwellArrowCarrier s n × Fin 4) := by
    funext i
    rcases i with ⟨k, a⟩
    rcases k with k | k | k <;> rfl
  have hD : D.submatrix E E =
      DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
        maxwellArrowParentMatrix m L x s e H J C := by
    dsimp only [D, E]
    rw [← Matrix.submatrix_mul_equiv _ _ (maxwellArrowOwnerEquiv s n)
      (maxwellArrowOwnerEquiv s n) (maxwellArrowOwnerEquiv s n),
      maxwell_normal_owner_gamma_reindex]
    rfl
  change mixedBilinear
    (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
      maxwellArrowParentMatrix m L x s e H J C)
    (DiracArrow.barVector (MaxwellArrowCarrier s n × Fin 4))
    (DiracArrow.columnVector (MaxwellArrowCarrier s n × Fin 4)) = _
  rw [← hD, ← hζ, ← hξ, mixed_bilinear_reindex]
  simp only [D, normalOwnerGamma, maxwellSpinScalarParent,
    ChargedDirichlet.normalParentMatrix, ChargedDirichlet.hidden,
    Matrix.fromBlocks_multiply, Matrix.mul_fromCols, Matrix.fromBlocks_mul_fromRows,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, add_zero, zero_add]
  simp only [mixedBilinear, Fintype.sum_sum_type, Matrix.fromBlocks,
    Matrix.fromCols, Matrix.fromRows, ζ, ξ, Sum.elim_inl, Sum.elim_inr,
    Matrix.of_apply, neg_zero, Matrix.zero_apply, zero_smul, Finset.sum_const_zero,
    Finset.sum_add_distrib, add_zero, zero_add]
  abel

/-- The source's listed mass, first-derivative, normal-neighbor,
boundary, and sampled-photon copies equal the literal weighted parent
before any owner has been integrated out. -/
theorem maxwell_local_arrow_sum_eq_weighted_parent (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    maxwellLocalArrowSum m L x s e H J C =
      DiracArrow.quadraticAction (MaxwellArrowCarrier s n × Fin 4)
        (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
          maxwellArrowParentMatrix m L x s e H J C) := by
  rw [maxwellLocalArrowSum, maxwell_mass_derivative_copies_eq,
    maxwell_constraint_copies_eq, maxwell_boundary_copies_eq, maxwell_photon_copies_eq,
    maxwell_weighted_parent_action_blocks]
  abel

/-- Additivity makes the real part of the displayed sum exactly the
sum of the common real pairings. Every term has the same `1/2 ReStr`
normalization; none of these equalities introduces a determinant factor. -/
theorem maxwell_local_arrow_real_pairings (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    maxwellLocalArrowCurvature m L x s e H J C =
      DiracArrow.ownerRealPart _ (maxwellMassCopies (n := n) m s) +
      DiracArrow.ownerRealPart _ (maxwellDerivativeCopies (n := n) s) +
      DiracArrow.ownerRealPart _ (maxwellConstraintCopies s H) +
      DiracArrow.ownerRealPart _ (maxwellBoundaryCopies s J) +
      DiracArrow.ownerRealPart _ (maxwellPhotonCopies L x s e C) := by
  simp only [maxwellLocalArrowCurvature, maxwellLocalArrowSum, DiracArrow.owner_real_part_add]

theorem maxwell_local_arrow_curvature_eq_weighted_parent
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    maxwellLocalArrowCurvature m L x s e H J C =
      DiracArrow.quadraticAction (MaxwellArrowCarrier s n × Fin 4)
        (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
          maxwellArrowParentMatrix m L x s e H J C) := by
  rw [maxwellLocalArrowCurvature, maxwell_local_arrow_sum_eq_weighted_parent]
  exact DiracArrow.owner_real_part_of_self_adjoint _ _
    (DiracArrow.quadratic_action_self_adjoint _ _
      (maxwell_arrow_weighted_parent_isHermitian m L x s e H J C))

/-- The previous block grouping and the literal local-copy grouping
are the same exterior-algebra element, not merely equal determinants. -/
theorem maxwell_local_arrow_eq_block_curvature (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    maxwellLocalArrowCurvature m L x s e H J C =
      maxwellArrowCurvature m L x s e H J C := by
  rw [maxwell_local_arrow_curvature_eq_weighted_parent, maxwell_arrow_curvature_eq_weighted_parent]

theorem maxwell_local_arrow_row_change (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    DiracArrow.gamma5RowSubstitution (maxwellLocalArrowCurvature m L x s e H J C) =
      DiracArrow.quadraticAction (MaxwellArrowCarrier s n × Fin 4)
        (maxwellArrowParentMatrix m L x s e H J C) := by
  rw [maxwell_local_arrow_eq_block_curvature]
  exact maxwell_arrow_curvature_row_change m L x s e H J C

theorem maxwell_local_arrow_curvature_gaussian (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s n × Fin 4))
      (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s n × Fin 4)).symm
        (IsNilpotent.exp (-maxwellLocalArrowCurvature m L x s e H J C))) =
      ChargedDirichlet.finiteBerezin (maxwellSpinScalarParent m L x s e H J C) := by
  rw [maxwell_local_arrow_eq_block_curvature]
  exact maxwell_arrow_curvature_gaussian m L x s e H J C

/-- The single free normalization is the same parent normalization.
An exact Poisson readout is stated explicitly here; a finite-mesh
normal limit must still use the separate normal-pushforward theorem. -/
theorem maxwell_local_arrow_relative_cutoff
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (hH : IsUnit (scalarSpinMatrix H).det)
    (hP : scalarSpinMatrix C * (scalarSpinMatrix H)⁻¹ * scalarSpinMatrix J =
      maxwellParentPoisson L s) :
    (SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s n × Fin 4))
      (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s n × Fin 4)).symm
        (IsNilpotent.exp (-maxwellLocalArrowCurvature m L x s e H J C)))) /
      (SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s n × Fin 4))
        (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s n × Fin 4)).symm
          (IsNilpotent.exp (-maxwellLocalArrowCurvature m L x s 0 H J C)))) =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) (e : ℂ) := by
  simp only [maxwell_local_arrow_eq_block_curvature]
  exact maxwell_arrow_relative_cutoff hm hL x s e H J C hH hP

end ParentAssembly

/-- The literal local curvature source obeys the same stipulated
normal pushforward when the hidden dimension varies. Finite regulators
need only converge to the Poisson readout; no exact finite-mesh readout
or source-determinant equality is assumed. -/
theorem maxwell_local_arrow_normal_pushforward {α : Type*} (f : Filter α)
    (N : α → Type*) [∀ a, Fintype (N a)] [∀ a, DecidableEq (N a)]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : ∀ a, Matrix (N a) (N a) ℂ) (J : ∀ a, Matrix (N a) s ℂ)
    (C : ∀ a, Matrix s (N a) ℂ)
    (hH : ∀ a, IsUnit (scalarSpinMatrix (H a)).det)
    (hP : Filter.Tendsto (fun a =>
        scalarSpinMatrix (C a) * (scalarSpinMatrix (H a))⁻¹ * scalarSpinMatrix (J a))
      f (nhds (maxwellParentPoisson L s))) :
    Filter.Tendsto (fun a =>
      (SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s (N a) × Fin 4))
        (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s (N a) × Fin 4)).symm
          (IsNilpotent.exp (-maxwellLocalArrowCurvature m L x s e (H a) (J a) (C a))))) /
      (SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s (N a) × Fin 4))
        (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s (N a) × Fin 4)).symm
          (IsNilpotent.exp (-maxwellLocalArrowCurvature m L x s 0 (H a) (J a) (C a))))))
      f (nhds (maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) (e : ℂ))) := by
  have h := maxwell_normal_parent_pushforward f (fun a => Fin 4 × N a) hm hL x s (e : ℂ)
    (fun a => scalarSpinMatrix (H a)) (fun a => scalarSpinMatrix (J a))
    (fun a => scalarSpinMatrix (C a)) hH hP
  simpa only [maxwell_local_arrow_curvature_gaussian, maxwellSpinScalarParent,
    Complex.ofReal_zero, mul_zero, zero_smul] using h

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Local Dirac curvature audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.DiracArrow.scalar_arrow_copy_eq,
    `UV.DiracArrow.scalar_arrow_column,
    `UV.DiracArrow.mixed_bilinear_readout,
    `UV.ExpandedFredholm.scalar_spin_readout_column,
    `UV.ExpandedFredholm.scalar_spin_readout_row,
    `UV.ExpandedFredholm.maxwell_mass_derivative_copies_eq,
    `UV.ExpandedFredholm.maxwell_constraint_neighbor_copies,
    `UV.ExpandedFredholm.maxwell_geometric_normal_copies,
    `UV.ExpandedFredholm.maxwell_mesh_readout_column,
    `UV.ExpandedFredholm.maxwell_mesh_readout_row,
    `UV.ExpandedFredholm.maxwell_photon_copies_eq,
    `UV.ExpandedFredholm.maxwell_weighted_parent_action_blocks,
    `UV.ExpandedFredholm.maxwell_local_arrow_sum_eq_weighted_parent,
    `UV.ExpandedFredholm.maxwell_local_arrow_real_pairings,
    `UV.ExpandedFredholm.maxwell_local_arrow_eq_block_curvature,
    `UV.ExpandedFredholm.maxwell_local_arrow_row_change,
    `UV.ExpandedFredholm.maxwell_local_arrow_curvature_gaussian,
    `UV.ExpandedFredholm.maxwell_local_arrow_relative_cutoff,
    `UV.ExpandedFredholm.maxwell_local_arrow_normal_pushforward]
  for name in roots do
    unless env.contains name do throwError "Missing local Dirac curvature root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.DiracArrow).isPrefixOf name || (`UV.ExpandedFredholm).isPrefixOf name ||
        (`UV.ChargedDirichlet).isPrefixOf name || (`UV.SectorPlane).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDirac" ||
        name.toString.startsWith "_private.UV.ExpandedFredholm" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved local Dirac curvature axiom {dependency}"
  Lean.logInfo m!"Local Dirac curvature roots passed: {roots.size}"
  Lean.logInfo m!"Local Dirac curvature namespace audit passed: {names.length}"
  Lean.logInfo m!"Local Dirac curvature transitive axioms: {state.axioms.toList}"
