import UV.PhysicalResidue

/-! Spectral projectors and overlap tests for the physical residue matrix
of a finite field multiplet at one isolated mass. -/

noncomputable section
namespace UV
open Matrix
open scoped InnerProductSpace ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- All eigenvectors of one eigenvalue are grouped before weighting the
projector. The eigenvalue may have arbitrary multiplicity. -/
def residueEigenprojector (U : Matrix.unitaryGroup n ℂ) (ev : n → ℝ) (eigenvalue : ℝ) :
    Matrix n n ℂ := residueSpectralMatrix U (fun i => if ev i = eigenvalue then 1 else 0)

/-- A sum over distinct positive eigenvalues in the chosen spectral basis. -/
def residuePositiveSpectralSum (U : Matrix.unitaryGroup n ℂ) (ev : n → ℝ)
    (weight : ℝ → ℝ) : Matrix n n ℂ :=
  ∑ t ∈ (Finset.univ.image ev).filter (0 < ·), weight t • residueEigenprojector U ev t

private theorem residue_spectral_add (U : Matrix.unitaryGroup n ℂ) (v w : n → ℝ) :
    residueSpectralMatrix U v + residueSpectralMatrix U w =
      residueSpectralMatrix U (fun i => v i + w i) := by
  unfold residueSpectralMatrix
  rw [← add_mul, ← mul_add, Matrix.diagonal_add]
  simp

private theorem residue_spectral_one (U : Matrix.unitaryGroup n ℂ) :
    residueSpectralMatrix U (fun _ => 1) = 1 := by
  simp [residueSpectralMatrix]

private theorem residue_spectral_scale (U : Matrix.unitaryGroup n ℂ) (k : ℝ) (v : n → ℝ) :
    k • residueSpectralMatrix U v = residueSpectralMatrix U (fun i => k * v i) := by
  unfold residueSpectralMatrix
  rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
  simp [Pi.smul_def, Complex.real_smul]

theorem residue_positive_spectral_sum (U : Matrix.unitaryGroup n ℂ) (ev : n → ℝ)
    (weight : ℝ → ℝ) : residuePositiveSpectralSum U ev weight =
      residueSpectralMatrix U (fun i => if 0 < ev i then weight (ev i) else 0) := by
  classical
  have H (s : Finset ℝ) :
      ∑ t ∈ s, weight t • residueEigenprojector U ev t =
        residueSpectralMatrix U (fun i => ∑ t ∈ s, if ev i = t then weight t else 0) := by
    induction s using Finset.induction_on with
    | empty => simp [residueSpectralMatrix]
    | @insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      rw [ih, residueEigenprojector, residue_spectral_scale, residue_spectral_add]
      congr 1
      funext i
      by_cases h : ev i = t <;> simp [h]
  rw [residuePositiveSpectralSum, H]
  congr 1
  funext i
  simp

theorem residue_eigenprojector_fixes_iff (U : Matrix.unitaryGroup n ℂ) (ev : n → ℝ)
    (t : ℝ) (x : n → ℂ) :
    (residueEigenprojector U ev t).mulVec x = x ↔
      (residueSpectralMatrix U ev).mulVec x = (t : ℂ) • x := by
  let A := (U : Matrix n n ℂ)
  let y := (star A).mulVec x
  have huy : A.mulVec y = x := by
    simp [A, y, Matrix.mulVec_mulVec]
  have hinj (v w : n → ℂ) (h : A.mulVec v = A.mulVec w) : v = w := by
    have H := congrArg (fun z => (star A).mulVec z) h
    simpa [A, Matrix.mulVec_mulVec] using H
  have he (d : n → ℝ) : (residueSpectralMatrix U d).mulVec x =
      A.mulVec (fun i => (d i : ℂ) * y i) := by
    simp only [residueSpectralMatrix, ← Matrix.mulVec_mulVec, A, y]
    congr 1
    funext i
    exact Matrix.mulVec_diagonal _ _ _
  rw [residueEigenprojector, he, he]
  constructor
  · intro h
    have hi := hinj _ y (h.trans huy.symm)
    rw [← huy, ← Matrix.mulVec_smul]
    congr 1
    funext i
    have H := congrFun hi i
    by_cases ht : ev i = t
    · simp [ht]
    · have : y i = 0 := by simpa [ht] using H.symm
      simp [this]
  · intro h
    rw [← huy, ← Matrix.mulVec_smul] at h
    have hi := hinj _ _ h
    rw [← huy]
    congr 1
    funext i
    by_cases ht : ev i = t
    · simp [ht]
    · have H : (ev i : ℂ) * y i = (t : ℂ) * y i := congrFun hi i
      have hz : y i = 0 := (mul_eq_zero.mp (show ((ev i : ℂ) - (t : ℂ)) * y i = 0 by
        rw [sub_mul, H, sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast ht))
      simp [hz]

/-- The range-only sum and its extension by the kernel projector both
normalize the residue. The latter has a two-sided inverse obtained by
weighting the positive projectors by square roots and retaining the kernel. -/
theorem physical_residue_exact_normalizers {Z : Matrix n n ℂ} (hZ : Z.PosSemidef) :
    let U := hZ.isHermitian.eigenvectorUnitary
    let ev := hZ.isHermitian.eigenvalues
    let P₀ := residueEigenprojector U ev 0
    let P := 1 - P₀
    let R := residuePositiveSpectralSum U ev (fun t => (Real.sqrt t)⁻¹)
    let T := R + P₀
    let B := residuePositiveSpectralSum U ev Real.sqrt + P₀
    T * B = 1 ∧ B * T = 1 ∧ T * Z * T.conjTranspose = P ∧
      R * Z * R.conjTranspose = P ∧ P₀.IsHermitian ∧ P₀ * P₀ = P₀ ∧
      ∀ x : n → ℂ, P₀.mulVec x = x ↔ Z.mulVec x = 0 := by
  let U := hZ.isHermitian.eigenvectorUnitary
  let ev := hZ.isHermitian.eigenvalues
  let z (i : n) : ℝ := if ev i = 0 then 1 else 0
  let p (i : n) : ℝ := if 0 < ev i then 1 else 0
  let r (i : n) : ℝ := if 0 < ev i then (Real.sqrt (ev i))⁻¹ else 0
  have he : Z = residueSpectralMatrix U ev := hZ.isHermitian.spectral_theorem
  have hpz : residueSpectralMatrix U p + residueSpectralMatrix U z = 1 := by
    rw [residue_spectral_add, ← residue_spectral_one U]
    congr 1
    funext i
    rcases (hZ.eigenvalues_nonneg i).eq_or_lt with h | h
    · simp [p,z,ev,h.symm]
    · simp [p,z,ev,h,h.ne']
  have hp := eq_sub_of_add_eq hpz
  have hz (i : n) := hZ.eigenvalues_nonneg i
  dsimp only
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ ∀ x : n → ℂ, (residueEigenprojector U ev 0).mulVec x = x ↔ Z.mulVec x = 0
  refine ⟨?_,?_,?_,?_,residueSpectralMatrix_adjoint _ _,?_,?_⟩
  · rw [residue_positive_spectral_sum, residue_positive_spectral_sum, residueEigenprojector,
      residue_spectral_add, residue_spectral_add, residueSpectralMatrix_mul, ← residue_spectral_one U]
    congr 1
    funext i
    rcases (hz i).eq_or_lt with h | h
    · simp [h.symm]
    · simp [h, h.ne', (Real.sqrt_pos.mpr h).ne']
  · rw [residue_positive_spectral_sum, residue_positive_spectral_sum, residueEigenprojector,
      residue_spectral_add, residue_spectral_add, residueSpectralMatrix_mul, ← residue_spectral_one U]
    congr 1
    funext i
    rcases (hz i).eq_or_lt with h | h
    · simp [h.symm]
    · simp [h, h.ne', (Real.sqrt_pos.mpr h).ne']
  · rw [residue_positive_spectral_sum, residueEigenprojector, residue_spectral_add, residueSpectralMatrix_adjoint]
    conv_lhs => lhs; rhs; rw [he]
    rw [residueSpectralMatrix_mul, residueSpectralMatrix_mul, ← hp]
    congr 1
    funext i
    change (r i + z i) * ev i * (r i + z i) = p i
    rcases (hz i).eq_or_lt with h | h
    · simp [r,z,p,ev,h.symm]
    · have H := residueNormalizerScalar_normalizes (hz i)
      simpa [r,z,p,ev,residueNormalizerScalar,h,h.ne'] using H
  · rw [residue_positive_spectral_sum, residueSpectralMatrix_adjoint, residueEigenprojector]
    conv_lhs => lhs; rhs; rw [he]
    rw [residueSpectralMatrix_mul, residueSpectralMatrix_mul, ← hp]
    congr 1
    funext i
    change r i * ev i * r i = p i
    rcases (hz i).eq_or_lt with h | h
    · simp [r,p,ev,h.symm]
    · have H := residueNormalizerScalar_normalizes (hz i)
      simpa [r,p,ev,residueNormalizerScalar,h,h.ne'] using H
  · unfold residueEigenprojector
    rw [residueSpectralMatrix_mul]
    congr 1
    funext i
    split <;> norm_num
  · intro x
    rw [he, residue_eigenprojector_fixes_iff]
    simp

section Overlaps
omit [DecidableEq n]
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (v : n → E) (c : n → ℂ)

private theorem residue_overlap_column (i : n) :
    ((physicalResidueGram v).mulVec c) i =
      ⟪∑ j, star (c j) • v j, v i⟫_ℂ := by
  simp [Matrix.mulVec, dotProduct, physicalResidueGram, Matrix.gram_apply,
    sum_inner, inner_smul_left, mul_comm]

private theorem residue_quadratic_inner :
    star c ⬝ᵥ (physicalResidueGram v).mulVec c =
      ⟪∑ j, star (c j) • v j, ∑ j, star (c j) • v j⟫_ℂ := by
  simp only [dotProduct, Pi.star_apply, residue_overlap_column, inner_sum, inner_smul_right]

/-- The quadratic form in an arbitrary external field channel is the
convergent sum of squared overlaps, including infinite state multiplicity. -/
theorem physical_residue_quadratic_overlap [CompleteSpace E] (basis : HilbertBasis ι ℂ E) :
    HasSum (fun α => ((‖∑ i, star (c i) * ⟪basis α, v i⟫_ℂ‖ ^ 2 : ℝ) : ℂ))
      (star c ⬝ᵥ (physicalResidueGram v).mulVec c) := by
  let u := ∑ j, star (c j) • v j
  rw [residue_quadratic_inner]
  convert basis.hasSum_inner_mul_inner u u using 1
  funext α
  rw [← inner_conj_symm u (basis α), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [u, inner_sum, inner_smul_right]

/-- A null direction of the physical residue is precisely a channel with
vanishing overlap with every one-particle basis state at this mass. -/
theorem physical_residue_null_iff_overlaps [CompleteSpace E] (basis : HilbertBasis ι ℂ E) :
    (physicalResidueGram v).mulVec c = 0 ↔
      ∀ α, ∑ i, star (c i) * ⟪basis α, v i⟫_ℂ = 0 := by
  let u := ∑ j, star (c j) • v j
  have he (α : ι) : ∑ i, star (c i) * ⟪basis α, v i⟫_ℂ = basis.repr u α := by
    simp [u, basis.repr_apply_apply]
  constructor
  · intro h α
    have hzero : ⟪u,u⟫_ℂ = 0 := by
      rw [← residue_quadratic_inner, h, dotProduct_zero]
    have hu : u = 0 := inner_self_eq_zero.mp hzero
    rw [he, hu]
    simp
  · intro h
    have hu : u = 0 := by
      apply basis.repr.injective
      ext α
      simpa [← he] using h α
    ext i
    rw [residue_overlap_column]
    change ⟪u, v i⟫_ℂ = 0
    simp [hu]

end Overlaps
end UV
