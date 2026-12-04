import UV.ExpandedFredholmAnalyticOperator
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import UV.ExpandedFredholmAnalyticDiracDomain
import UV.ExpandedFredholmAnalyticAdjoint
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Lean.Util.CollectAxioms

/-! Actual operator identification, canonical chirality and real-charge
positivity for the ordinary nuclear Dirac determinant. The three original
uncompiled construction blocks are preserved in closed sections. Physical
Maxwell-field identification and graph/averaging transfer remain separate.
-/

noncomputable section

namespace UV.ExpandedFredholm

section Representation

/-! Finite Hilbert-space compressions identify the ordinary nuclear
Fredholm determinant independently of its rank-one representation.

The finite compression is the actual matrix of the represented bounded
operator. Sylvester's finite matrix identity identifies it with the
projected principal-minor series; dominated convergence then removes the
orthogonal projection. No determinant equality is assumed from an
operator equality.
-/

open Filter Matrix
open scoped Topology InnerProductSpace ComplexConjugate



variable {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The actual finite orthogonal projection onto the indicated Hilbert
basis vectors, expressed using the checked rank-one operator definition. -/
def nuclearBasisProjection (b : HilbertBasis J ℂ H) (s : Finset J) : H →L[ℂ] H :=
  nuclearCut b b s

theorem nuclear_basis_projection_apply (b : HilbertBasis J ℂ H) (s : Finset J)
    (x : H) : nuclearBasisProjection b s x = ∑ j ∈ s, inner ℂ (b j) x • b j :=
  nuclear_cut_apply b b s x

theorem nuclear_basis_projection_norm_le (b : HilbertBasis J ℂ H) (s : Finset J)
    (x : H) : ‖nuclearBasisProjection b s x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrArg Complex.re
    (b.orthonormal.inner_sum (fun j => inner ℂ (b j) x) (fun j => inner ℂ (b j) x) s)
  change Complex.re _ = _ at h
  rw [← RCLike.re_to_complex] at h
  have hnorm : ‖nuclearBasisProjection b s x‖ ^ 2 =
      ∑ j ∈ s, ‖inner ℂ (b j) x‖ ^ 2 := by
    simpa only [nuclear_basis_projection_apply, ← @norm_sq_eq_re_inner ℂ,
      Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq] using h
  rw [hnorm]
  exact b.orthonormal.sum_inner_products_le x

theorem nuclear_basis_projection_tendsto (b : HilbertBasis J ℂ H) (x : H) :
    Tendsto (fun s => nuclearBasisProjection b s x) atTop (𝓝 x) := by
  simpa only [nuclear_basis_projection_apply, b.repr_apply_apply] using b.hasSum_repr x

/-- The finite matrix entries use the actual represented operator. -/
def nuclearBasisSection (b : HilbertBasis J ℂ H) (s : Finset J)
    (T : H →L[ℂ] H) : Matrix s s ℂ := fun i j => inner ℂ (b i) (T (b j))

theorem nuclear_projected_summable (b : HilbertBasis J ℂ H) (s : Finset J)
    (v u : I → H) (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Summable (fun i => ‖v i‖ * ‖nuclearBasisProjection b s (u i)‖) :=
  hs.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left
      (nuclear_basis_projection_norm_le b s (u i)) (norm_nonneg _))

theorem nuclear_projected_minor_bound [DecidableEq I]
    (b : HilbertBasis J ℂ H) (s : Finset J) (v u : I → H) (t : Finset I) :
    ‖nuclearMinor v (fun i => nuclearBasisProjection b s (u i)) t‖ ≤
      ∏ i ∈ t, (‖v i‖ * ‖u i‖) := by
  apply (nuclear_minor_norm_le v (fun i => nuclearBasisProjection b s (u i)) t).trans
  exact Finset.prod_le_prod
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun i _ => mul_le_mul_of_nonneg_left
      (nuclear_basis_projection_norm_le b s (u i)) (norm_nonneg _))

theorem nuclear_projected_minor_tendsto [DecidableEq I]
    (b : HilbertBasis J ℂ H) (v u : I → H) (t : Finset I) :
    Tendsto (fun s => nuclearMinor v (fun i => nuclearBasisProjection b s (u i)) t)
      atTop (𝓝 (nuclearMinor v u t)) := by
  have hm : Tendsto
      (fun s : Finset J => Matrix.of
        (fun i j : t => -inner ℂ (v i) (nuclearBasisProjection b s (u j))))
      atTop (𝓝 (Matrix.of (fun i j : t => -inner ℂ (v i) (u j)))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      (tendsto_const_nhds.inner (𝕜 := ℂ) (nuclear_basis_projection_tendsto b (u j))).neg
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hm

/-- Strong orthogonal cutoffs converge to the actual ordinary nuclear
determinant, dominated by the summable principal-minor norm products. -/
theorem nuclear_projected_det_tendsto [DecidableEq I]
    (b : HilbertBasis J ℂ H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Tendsto (fun s => SectorPlane.schurNuclearDet v
      (fun i => nuclearBasisProjection b s (u i))) atTop
      (𝓝 (SectorPlane.schurNuclearDet v u)) :=
  tendsto_tsum_of_dominated_convergence
    (products_summable _ (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs)
    (nuclear_projected_minor_tendsto b v u)
    (Eventually.of_forall fun s t => nuclear_projected_minor_bound b s v u t)

/-- Finite Sylvester identity for a nuclear head and a basis cutoff. -/
theorem nuclear_projected_head_det [DecidableEq I] [DecidableEq J]
    (b : HilbertBasis J ℂ H) (v u : I → H) (s : Finset J) (t : Finset I) :
    (nuclearSectionMatrix v (fun i => nuclearBasisProjection b s (u i)) t).det =
      (1 - nuclearBasisSection b s (nuclearCut v u t)).det := by
  let A : Matrix t s ℂ := fun i j => inner ℂ (v i) (b j)
  let B : Matrix s t ℂ := fun i j => inner ℂ (b i) (u j)
  have hAB : A * B = Matrix.of
      (fun i j : t => inner ℂ (v i) (nuclearBasisProjection b s (u j))) := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply,
      nuclear_basis_projection_apply, inner_sum, inner_smul_right]
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hBA : B * A = nuclearBasisSection b s (nuclearCut v u t) := by
    ext i j
    simp only [A, B, Matrix.mul_apply, nuclearBasisSection,
      nuclear_cut_apply, inner_sum, inner_smul_right]
    rw [← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  change (1 - Matrix.of
    (fun i j : t => inner ℂ (v i) (nuclearBasisProjection b s (u j)))).det = _
  rw [← hAB, ← hBA]
  exact Matrix.det_one_sub_mul_comm A B

variable [CompleteSpace H]

/-- Each fixed Hilbert-space compression determinant depends only on the
actual bounded operator, even for an infinite nuclear representation. -/
theorem nuclear_projected_det_eq_section [DecidableEq I] [DecidableEq J]
    (b : HilbertBasis J ℂ H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (s : Finset J) :
    SectorPlane.schurNuclearDet v (fun i => nuclearBasisProjection b s (u i)) =
      (1 - nuclearBasisSection b s (nuclearOperator v u)).det := by
  have hm : Tendsto (fun t : Finset I => nuclearBasisSection b s (nuclearCut v u t))
      atTop (𝓝 (nuclearBasisSection b s (nuclearOperator v u))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_const_nhds.inner (𝕜 := ℂ)
        (((ContinuousLinearMap.apply ℂ H (b j)).continuous.tendsto _).comp
          (nuclear_cut_tendsto v u hs))
  have hd := continuous_id.matrix_det.continuousAt.tendsto.comp (hm.const_sub 1)
  apply tendsto_nhds_unique
    (nuclear_section_tendsto v (fun i => nuclearBasisProjection b s (u i))
      (nuclear_projected_summable b s v u hs))
  exact hd.congr (fun t => (nuclear_projected_head_det b v u s t).symm)

/-- The ordinary Fredholm determinant is the limit of the actual
operator matrices on finite Hilbert-basis subspaces. -/
theorem nuclear_basis_section_det_tendsto [DecidableEq I] [DecidableEq J]
    (b : HilbertBasis J ℂ H) (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) :
    Tendsto (fun s => (1 - nuclearBasisSection b s (nuclearOperator v u)).det)
      atTop (𝓝 (SectorPlane.schurNuclearDet v u)) :=
  (nuclear_projected_det_tendsto b v u hs).congr
    (fun s => nuclear_projected_det_eq_section b v u hs s)

/-- Two summable rank-one families representing the same actual
bounded operator have exactly the same ordinary Fredholm determinant. -/
theorem nuclear_det_congr_operator {I' : Type*} [DecidableEq I] [DecidableEq I']
    (v u : I → H) (v' u' : I' → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    (hs' : Summable (fun i => ‖v' i‖ * ‖u' i‖))
    (heq : nuclearOperator v u = nuclearOperator v' u') :
    SectorPlane.schurNuclearDet v u = SectorPlane.schurNuclearDet v' u' := by
  classical
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have h := nuclear_basis_section_det_tendsto b v u hs
  rw [heq] at h
  exact tendsto_nhds_unique h (nuclear_basis_section_det_tendsto b v' u' hs')


end Representation

section DiracChirality

/-! Canonical gamma5 and actual operator conjugacy on Fourier spinors.

The chiral involution is constructed from the same four explicit Euclidean
gamma matrices as the Dirac symbol. Its conjugacy with the actual free
inverse is proved on the whole Fourier Hilbert space. The final operator
identities deliberately retain the order of the two factors: gamma5
conjugation produces G-adjoint times B, whereas the adjoint reverses them.
Determinant reality still needs the cyclic representation identification;
it is not assumed or inferred merely from these operator identities.
-/

open Filter
open scoped InnerProductSpace ComplexConjugate ENNReal Topology



def diracGamma5 : DiracMatrix :=
  euclideanGamma 0 * euclideanGamma 1 * euclideanGamma 2 * euclideanGamma 3

theorem dirac_gamma5_diagonal :
    diracGamma5 = Matrix.diagonal ![(-1 : ℂ), 1, 1, -1] := by
  have h01 : euclideanGamma 0 * euclideanGamma 1 =
      Matrix.diagonal ![Complex.I, Complex.I, -Complex.I, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]
  have h23 : euclideanGamma 2 * euclideanGamma 3 =
      Matrix.diagonal ![Complex.I, -Complex.I, Complex.I, -Complex.I] := by
    change !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0] *
      !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0;
        0, 0, 0, Complex.I; 0, 0, -Complex.I, 0] = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal]
  rw [diracGamma5, mul_assoc, h01, h23]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diagonal, Complex.I_sq]

theorem dirac_gamma5_isHermitian : Matrix.IsHermitian diracGamma5 := by
  change diracGamma5.conjTranspose = diracGamma5
  rw [dirac_gamma5_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, Matrix.diagonal]

theorem dirac_gamma5_square : diracGamma5 * diracGamma5 = 1 := by
  rw [dirac_gamma5_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal, Matrix.one_apply]

theorem dirac_gamma5_anticommutes (j : Fin 4) :
    diracGamma5 * euclideanGamma j = -(euclideanGamma j * diracGamma5) := by
  rw [dirac_gamma5_diagonal]
  ext i k
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  fin_cases j <;> fin_cases i <;> fin_cases k <;>
    norm_num [euclideanGamma]

theorem dirac_gamma5_slash_anticommutes (k : DiracMomentum) :
    diracGamma5 * diracSlash k = -(diracSlash k * diracGamma5) := by
  simp only [diracSlash, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, dirac_gamma5_anticommutes, smul_neg, Finset.sum_neg_distrib]

theorem dirac_gamma5_slash_conjugacy (k : DiracMomentum) :
    diracGamma5 * diracSlash k * diracGamma5 = -diracSlash k := by
  rw [dirac_gamma5_slash_anticommutes, neg_mul, mul_assoc,
    dirac_gamma5_square, Matrix.mul_one]

theorem free_dirac_numerator_adjoint (m : ℝ) (k : DiracMomentum) :
    (freeDiracNumerator m k).conjTranspose = freeDiracSymbol m k := by
  simp [freeDiracNumerator, freeDiracSymbol, Matrix.conjTranspose_smul,
    (dirac_slash_isHermitian k).eq]

theorem dirac_gamma5_numerator_conjugacy (m : ℝ) (k : DiracMomentum) :
    diracGamma5 * freeDiracNumerator m k * diracGamma5 = freeDiracSymbol m k := by
  rw [freeDiracNumerator, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    dirac_gamma5_slash_conjugacy, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, dirac_gamma5_square]
  simp only [smul_neg, neg_smul, neg_neg, freeDiracSymbol]

theorem dirac_gamma5_propagator_adjoint (m : ℝ) (k : DiracMomentum) :
    diracGamma5 * freeDiracPropagator m k * diracGamma5 =
      (freeDiracPropagator m k).conjTranspose := by
  simp only [freeDiracPropagator, mul_smul_comm, smul_mul_assoc,
    dirac_gamma5_numerator_conjugacy, Matrix.conjTranspose_smul,
    free_dirac_numerator_adjoint]
  simp

def diracChiralityFiber : DiracSpinor →L[ℂ] DiracSpinor :=
  Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) diracGamma5

theorem dirac_chirality_fiber_square : diracChiralityFiber * diracChiralityFiber = 1 := by
  simpa only [diracChiralityFiber, map_mul, map_one] using
    congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) dirac_gamma5_square

theorem dirac_chirality_fiber_adjoint : diracChiralityFiber.adjoint = diracChiralityFiber := by
  have h := congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
    dirac_gamma5_isHermitian.eq
  change Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (star diracGamma5) = Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) diracGamma5 at h
  simpa only [map_star, ContinuousLinearMap.star_eq_adjoint, diracChiralityFiber] using h

theorem dirac_chirality_fiber_norm (x : DiracSpinor) : ‖diracChiralityFiber x‖ = ‖x‖ := by
  apply diracChiralityFiber.norm_map_iff_adjoint_comp_self.mpr ?_ x
  change diracChiralityFiber.adjoint * diracChiralityFiber = 1
  rw [dirac_chirality_fiber_adjoint, dirac_chirality_fiber_square]

theorem free_dirac_inverse_fiber_chirality (m : ℝ) (k : DiracMomentum) :
    diracChiralityFiber * freeDiracInverseFiber m k * diracChiralityFiber =
      (freeDiracInverseFiber m k).adjoint := by
  have h := congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
    (dirac_gamma5_propagator_adjoint m k)
  change Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (diracGamma5 * freeDiracPropagator m k * diracGamma5) =
    Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (star (freeDiracPropagator m k)) at h
  simpa only [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    diracChiralityFiber, freeDiracInverseFiber] using h

private theorem chirality_sequence_mem {I : Type*} (x : DiracFourierSpace I) :
    Memℓp (fun i => diracChiralityFiber (x i)) 2 := by
  apply memℓp_gen
  simpa only [dirac_chirality_fiber_norm] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private def chiralityLinear (I : Type*) : DiracFourierSpace I →ₗ[ℂ] DiracFourierSpace I where
  toFun x := ⟨fun i => diracChiralityFiber (x i), chirality_sequence_mem x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change diracChiralityFiber (x i + y i) = _
    exact map_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change diracChiralityFiber (c • x i) = _
    exact map_smul _ _ _

private theorem chiralityLinear_norm {I : Type*} (x : DiracFourierSpace I) :
    ‖chiralityLinear I x‖ = ‖x‖ := by
  have hsq : ‖chiralityLinear I x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h₁ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (chiralityLinear I x)
    have h₂ := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h₁ h₂
    rw [h₁, h₂]
    exact tsum_congr (fun i => congrArg (fun t : ℝ => t ^ 2) (dirac_chirality_fiber_norm (x i)))
  nlinarith [norm_nonneg (chiralityLinear I x), norm_nonneg x]

private theorem chiralityLinear_involutive {I : Type*} (x : DiracFourierSpace I) :
    chiralityLinear I (chiralityLinear I x) = x := by
  apply lp.ext
  funext i
  change (diracChiralityFiber * diracChiralityFiber) (x i) = x i
  rw [dirac_chirality_fiber_square]
  rfl

/-- The canonical chiral involution as an actual unitary on all Fourier spinors. -/
def diracChirality (I : Type*) : DiracFourierSpace I ≃ₗᵢ[ℂ] DiracFourierSpace I :=
  LinearIsometryEquiv.ofLinearIsometry
    { chiralityLinear I with norm_map' := chiralityLinear_norm }
    (chiralityLinear I)
    (by apply LinearMap.ext; intro x; exact chiralityLinear_involutive x)
    (by apply LinearMap.ext; intro x; exact chiralityLinear_involutive x)

def diracChiralityOp (I : Type*) : DiracFourierSpace I →L[ℂ] DiracFourierSpace I :=
  (diracChirality I).toContinuousLinearEquiv.toContinuousLinearMap

theorem dirac_chirality_apply {I : Type*} (x : DiracFourierSpace I) (i : I) :
    diracChiralityOp I x i = diracChiralityFiber (x i) := rfl

theorem dirac_chirality_square (I : Type*) : diracChiralityOp I * diracChiralityOp I = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact chiralityLinear_involutive x

theorem dirac_chirality_adjoint (I : Type*) : (diracChiralityOp I).adjoint = diracChiralityOp I := by
  change (diracChirality I : DiracFourierSpace I →L[ℂ] DiracFourierSpace I).adjoint =
    (diracChirality I : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  ext x
  rfl

/-- The actual bounded inverse multiplier obeys gamma5-adjoint conjugacy. -/
theorem free_dirac_inverse_chirality {I : Type*} {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) :
    diracChiralityOp I * freeDiracInverse hm q * diracChiralityOp I =
      (freeDiracInverse hm q).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  change inner ℂ ((diracChiralityFiber * freeDiracInverseFiber m (q i) *
    diracChiralityFiber) (x i)) (y i) = inner ℂ (x i) (freeDiracInverseFiber m (q i) (y i))
  rw [free_dirac_inverse_fiber_chirality]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Gamma5 conjugation keeps the order G-adjoint times B. -/
theorem relative_dirac_chirality {I : Type*} {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (hB : diracChiralityOp I * B * diracChiralityOp I = -B) (e : ℝ) :
    diracChiralityOp I * relativeDirac hm q B e * diracChiralityOp I =
      1 - (Complex.I * (e : ℂ)) • ((freeDiracInverse hm q).adjoint * B) := by
  let C := diracChiralityOp I
  let G := freeDiracInverse hm q
  have hfac : C * (G * B) * C = (C * G * C) * (C * B * C) := by
    calc
      _ = (C * G) * (C * C) * (B * C) := by
        rw [show C * C = 1 from dirac_chirality_square I]
        simp only [mul_one, mul_assoc]
      _ = _ := by simp only [mul_assoc]
  change C * (1 + (Complex.I * (e : ℂ)) • (G * B)) * C = _
  have hlin : C * (1 + (Complex.I * (e : ℂ)) • (G * B)) * C =
      C * C + (Complex.I * (e : ℂ)) • (C * (G * B) * C) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_add, map_smul]
  rw [hlin, show C * C = 1 from dirac_chirality_square I]
  rw [hfac, free_dirac_inverse_chirality hm q, hB]
  simp only [mul_neg, smul_neg, sub_eq_add_neg]

/-- Taking the adjoint reverses the factors, producing B times G-adjoint. -/
theorem relative_dirac_adjoint {I : Type*} {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (hB : B.toLinearMap.IsSymmetric) (e : ℝ) :
    (relativeDirac hm q B e).adjoint =
      1 - (Complex.I * (e : ℂ)) • (B * (freeDiracInverse hm q).adjoint) := by
  change star (1 + (Complex.I * (e : ℂ)) • (freeDiracInverse hm q * B)) = _
  simp [star_add, star_one, star_smul, star_mul, ContinuousLinearMap.star_eq_adjoint,
    hB.clm_adjoint_eq, sub_eq_add_neg, mul_comm]

section ActualNuclearOperators

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem nuclear_rank_one_adjoint (v u : H) : (nuclearRankOne v u).adjoint = nuclearRankOne u v := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp only [nuclear_rank_one_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

theorem nuclear_operator_adjoint (v u : J → H)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖)) :
    (nuclearOperator v u).adjoint = nuclearOperator u v := by
  have hs' : Summable (fun j => ‖u j‖ * ‖v j‖) := by simpa only [mul_comm] using hs
  have hcut (s : Finset J) : (nuclearCut v u s).adjoint = nuclearCut u v s := by
    simp only [nuclearCut, map_sum, nuclear_rank_one_adjoint]
  have ht := ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto
    (nuclearOperator v u)).comp (nuclear_cut_tendsto v u hs)
  have ht' : Tendsto (fun s : Finset J => nuclearCut u v s) atTop
      (𝓝 (nuclearOperator v u).adjoint) := by simpa only [Function.comp_def, hcut] using ht
  exact tendsto_nhds_unique ht' (nuclear_cut_tendsto u v hs')

/-- The explicit mapped family represents the actual product B times T. -/
theorem nuclear_operator_map_left (B : H →L[ℂ] H) (v u : J → H)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖)) :
    nuclearOperator v (fun j => B (u j)) = B * nuclearOperator v u := by
  have hcut (s : Finset J) : nuclearCut v (fun j => B (u j)) s = B * nuclearCut v u s := by
    ext x
    change nuclearCut v (fun j => B (u j)) s x = B (nuclearCut v u s x)
    simp only [nuclear_cut_apply, map_sum, map_smul]
  have ht := (nuclear_cut_tendsto v u hs).const_mul B
  have ht' : Tendsto (fun s : Finset J => nuclearCut v (fun j => B (u j)) s) atTop
      (𝓝 (B * nuclearOperator v u)) := by simpa only [hcut] using ht
  exact tendsto_nhds_unique
    (nuclear_cut_tendsto v (fun j => B (u j)) (nuclear_map_summable B v u hs)) ht'

/-- The adjoint-mapped left family represents the actual product T times B. -/
theorem nuclear_operator_map_right (B : H →L[ℂ] H) (v u : J → H)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖)) :
    nuclearOperator (fun j => B.adjoint (v j)) u = nuclearOperator v u * B := by
  have hcut (s : Finset J) : nuclearCut (fun j => B.adjoint (v j)) u s = nuclearCut v u s * B := by
    ext x
    change nuclearCut (fun j => B.adjoint (v j)) u s x = nuclearCut v u s (B x)
    simp only [nuclear_cut_apply, ContinuousLinearMap.adjoint_inner_left]
  have ht := (nuclear_cut_tendsto v u hs).mul_const B
  have ht' : Tendsto (fun s : Finset J => nuclearCut (fun j => B.adjoint (v j)) u s) atTop
      (𝓝 (nuclearOperator v u * B)) := by simpa only [hcut] using ht
  exact tendsto_nhds_unique
    (nuclear_cut_tendsto (fun j => B.adjoint (v j)) u
      (nuclear_bounded_exchange_summable B v u hs)) ht'

end ActualNuclearOperators

/-- Gamma5 maps the actual summable rank-one representation to the
conjugated bounded operator, with no determinant-identification premise. -/
theorem nuclear_operator_chirality {J I : Type*} (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖)) :
    nuclearOperator (fun j => diracChiralityOp I (v j))
      (fun j => diracChiralityOp I (u j)) =
      diracChiralityOp I * nuclearOperator v u * diracChiralityOp I := by
  have hs' : Summable (fun j => ‖diracChiralityOp I (v j)‖ * ‖u j‖) := by
    simpa only [dirac_chirality_adjoint] using
      nuclear_bounded_exchange_summable (diracChiralityOp I) v u hs
  rw [nuclear_operator_map_left (diracChiralityOp I) _ u hs']
  have h := nuclear_operator_map_right (diracChiralityOp I) v u hs
  rw [dirac_chirality_adjoint] at h
  rw [h, mul_assoc]


end DiracChirality

section DiracReality

/-! Reality and positivity for the actual relative Dirac determinant
of a summable nuclear interaction on Fourier spinors.

The interaction is the actual norm-summed operator of the supplied
rank-one family. Its symmetry and canonical chiral relation are explicit
hypotheses to be derived from a physical field construction. Determinant
reality is proved using representation independence and bounded-factor
exchange, preserving the reversed order of the adjoint factors.
-/

open Complex
open scoped InnerProductSpace ComplexConjugate



variable {I J : Type*} [DecidableEq J]

/-- The ordinary determinant of I+i z G B, using the actual nuclear
family for B and the canonical free inverse G. -/
def diracNuclearDet {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum)
    (v u : J → DiracFourierSpace I) (z : ℂ) : ℂ :=
  SectorPlane.schurNuclearDet v
    (fun j => (-(Complex.I * z)) • freeDiracInverse hm q (u j))

theorem dirac_nuclear_det_differentiable {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖)) :
    Differentiable ℂ (diracNuclearDet hm q v u) := by
  have h := nuclear_det_differentiable v (fun j => freeDiracInverse hm q (u j))
    (nuclear_map_summable (freeDiracInverse hm q) v u hs)
  exact h.comp ((differentiable_id.const_mul Complex.I).neg)

theorem dirac_nuclear_det_zero {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (v u : J → DiracFourierSpace I) :
    diracNuclearDet hm q v u 0 = 1 := by
  simpa only [diracNuclearDet, mul_zero, neg_zero] using
    nuclear_det_zero v (fun j => freeDiracInverse hm q (u j))

theorem dirac_nuclear_det_real_charge_ne_zero {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖))
    (hB : (nuclearOperator v u).toLinearMap.IsSymmetric) (e : ℝ) :
    diracNuclearDet hm q v u (e : ℂ) ≠ 0 := by
  let A := (-(Complex.I * (e : ℂ))) • freeDiracInverse hm q
  apply dirac_nuclear_det_ne_zero hm q (nuclearOperator v u) hB e v
    (fun j => A (u j)) (nuclear_map_summable A v u hs)
  change nuclearOperator v (fun j => A (u j)) =
    -((Complex.I * (e : ℂ)) • (freeDiracInverse hm q * nuclearOperator v u))
  rw [nuclear_operator_map_left A v u hs]
  apply ContinuousLinearMap.ext
  intro x
  simp only [A, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply, neg_smul]

set_option maxHeartbeats 1200000 in
/-- Canonical gamma5 conjugation and actual nuclear cyclicity prove
reality for every real charge, with no determinant-reality premise. -/
theorem dirac_nuclear_det_conj {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖))
    (hB : (nuclearOperator v u).toLinearMap.IsSymmetric)
    (hC : diracChiralityOp I * nuclearOperator v u * diracChiralityOp I =
      -nuclearOperator v u) (e : ℝ) :
    conj (diracNuclearDet hm q v u (e : ℂ)) = diracNuclearDet hm q v u (e : ℂ) := by
  let C := diracChiralityOp I
  let G := freeDiracInverse hm q
  let B := nuclearOperator v u
  let A := (-(Complex.I * (e : ℂ))) • G
  have hs' : Summable (fun j => ‖u j‖ * ‖v j‖) := by simpa only [mul_comm] using hs
  have hsA := nuclear_map_summable A v u hs
  have hsAd := nuclear_map_summable A.adjoint v u hs
  have hsAd' := nuclear_map_summable A.adjoint u v hs'
  have hcn (x : DiracFourierSpace I) : ‖C x‖ = ‖x‖ := (diracChirality I).norm_map x
  have hsC : Summable (fun j => ‖C (v j)‖ * ‖C (A (u j))‖) := by
    simpa only [hcn] using hsA
  have hAA : C * A * C = -A.adjoint := by
    have hleft : C * A * C = (-(Complex.I * (e : ℂ))) • (C * G * C) := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [A, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]
    rw [hleft, show C * G * C = G.adjoint from free_dirac_inverse_chirality hm q]
    change (-(Complex.I * (e : ℂ))) • G.adjoint =
      -star ((-(Complex.I * (e : ℂ))) • G)
    simp [star_smul, ContinuousLinearMap.star_eq_adjoint, mul_comm]
  have hfac : C * (A * B) * C = A.adjoint * B := by
    calc
      _ = (C * A) * (C * C) * (B * C) := by
        rw [show C * C = 1 from dirac_chirality_square I]
        simp only [mul_one, mul_assoc]
      _ = (C * A * C) * (C * B * C) := by simp only [mul_assoc]
      _ = (-A.adjoint) * (-B) := by rw [hAA, hC]
      _ = _ := neg_mul_neg _ _
  change conj (SectorPlane.schurNuclearDet v (fun j => A (u j))) = _
  calc
    _ = SectorPlane.schurNuclearDet (fun j => A (u j)) v := nuclear_det_conj _ _
    _ = SectorPlane.schurNuclearDet u (fun j => A.adjoint (v j)) := by
      simpa only [ContinuousLinearMap.adjoint_adjoint] using
        (nuclear_det_bounded_exchange A.adjoint u v).symm
    _ = SectorPlane.schurNuclearDet v (fun j => A.adjoint (u j)) := by
      apply nuclear_det_congr_operator u (fun j => A.adjoint (v j)) v
        (fun j => A.adjoint (u j)) hsAd' hsAd
      have hsym : nuclearOperator u v = nuclearOperator v u :=
        (nuclear_operator_adjoint v u hs).symm.trans hB.clm_adjoint_eq
      calc
        _ = A.adjoint * nuclearOperator u v :=
          nuclear_operator_map_left A.adjoint u v hs'
        _ = A.adjoint * nuclearOperator v u :=
          congrArg (fun T => A.adjoint * T) hsym
        _ = _ := (nuclear_operator_map_left A.adjoint v u hs).symm
    _ = SectorPlane.schurNuclearDet (fun j => C (v j)) (fun j => C (A (u j))) := by
      apply nuclear_det_congr_operator v (fun j => A.adjoint (u j))
        (fun j => C (v j)) (fun j => C (A (u j))) hsAd hsC
      calc
        _ = A.adjoint * B := nuclear_operator_map_left A.adjoint v u hs
        _ = C * (A * B) * C := hfac.symm
        _ = C * nuclearOperator v (fun j => A (u j)) * C :=
          congrArg (fun T => C * T * C) (nuclear_operator_map_left A v u hs).symm
        _ = _ := (nuclear_operator_chirality v (fun j => A (u j)) hsA).symm
    _ = SectorPlane.schurNuclearDet v (fun j => A (u j)) :=
      nuclear_det_isometry (diracChirality I).toLinearIsometry v (fun j => A (u j))

theorem dirac_nuclear_det_im_zero {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖))
    (hB : (nuclearOperator v u).toLinearMap.IsSymmetric)
    (hC : diracChiralityOp I * nuclearOperator v u * diracChiralityOp I =
      -nuclearOperator v u) (e : ℝ) :
    (diracNuclearDet hm q v u (e : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (dirac_nuclear_det_conj hm q v u hs hB hC e)

/-- Continuity, the actual real-charge nonvanishing theorem, and the
value one at zero fix the positive sign on the entire real axis. -/
theorem dirac_nuclear_det_re_pos {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖))
    (hB : (nuclearOperator v u).toLinearMap.IsSymmetric)
    (hC : diracChiralityOp I * nuclearOperator v u * diracChiralityOp I =
      -nuclearOperator v u) (e : ℝ) :
    0 < (diracNuclearDet hm q v u (e : ℂ)).re := by
  have hc : Continuous (fun t : ℝ => (diracNuclearDet hm q v u (t : ℂ)).re) :=
    Complex.continuous_re.comp ((dirac_nuclear_det_differentiable hm q v u hs).continuous.comp
      Complex.continuous_ofReal)
  have hn (t : ℝ) : (diracNuclearDet hm q v u (t : ℂ)).re ≠ 0 := by
    intro ht
    apply dirac_nuclear_det_real_charge_ne_zero hm q v u hs hB t
    apply Complex.ext
    · exact ht
    · exact dirac_nuclear_det_im_zero hm q v u hs hB hC t
  by_contra hp
  have he : (diracNuclearDet hm q v u (e : ℂ)).re ≤ 0 := le_of_not_gt hp
  have hz : 0 ≤ (diracNuclearDet hm q v u ((0 : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_zero, dirac_nuclear_det_zero, Complex.one_re, zero_le_one]
  obtain ⟨t, ht⟩ := intermediate_value_univ e 0 hc ⟨he, hz⟩
  exact hn t ht


end DiracReality

end UV.ExpandedFredholm

/- The ordinary strict compilation checks all explicit new roots and their
transitive axioms in one shared traversal. The independent repository audit
remains a final gate. -/
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Fredholm axiom audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[`UV.ExpandedFredholm.dirac_slash_isHermitian,
      `UV.ExpandedFredholm.free_dirac_fiber_mass,
      `UV.ExpandedFredholm.free_dirac_fiber_mul_inverse,
      `UV.ExpandedFredholm.free_dirac_inverse_fiber_mul_symbol,
      `UV.ExpandedFredholm.free_dirac_fiber_inverse_apply,
      `UV.ExpandedFredholm.free_dirac_inverse_fiber_symbol_apply,
      `UV.ExpandedFredholm.free_dirac_inverse_fiber_norm_le,
      `UV.ExpandedFredholm.free_dirac_inverse_apply,
      `UV.ExpandedFredholm.free_dirac_inverse_norm_le,
      `UV.ExpandedFredholm.free_dirac_apply_apply,
      `UV.ExpandedFredholm.free_dirac_inverse_mem_domain,
      `UV.ExpandedFredholm.free_dirac_apply_inverse,
      `UV.ExpandedFredholm.free_dirac_inverse_apply_domain,
      `UV.ExpandedFredholm.free_dirac_domain_mass,
      `UV.ExpandedFredholm.relative_dirac_kernel_representation,
      `UV.ExpandedFredholm.relative_dirac_kernel_mem_domain,
      `UV.ExpandedFredholm.relative_dirac_kernel_domain_apply,
      `UV.ExpandedFredholm.relative_dirac_kernel_eq_zero,
      `UV.ExpandedFredholm.relative_dirac_injective,
      `UV.ExpandedFredholm.dirac_nuclear_det_ne_zero,
      `UV.ExpandedFredholm.nuclear_basis_projection_apply,
      `UV.ExpandedFredholm.nuclear_basis_projection_norm_le,
      `UV.ExpandedFredholm.nuclear_basis_projection_tendsto,
      `UV.ExpandedFredholm.nuclear_projected_summable,
      `UV.ExpandedFredholm.nuclear_projected_minor_bound,
      `UV.ExpandedFredholm.nuclear_projected_minor_tendsto,
      `UV.ExpandedFredholm.nuclear_projected_det_tendsto,
      `UV.ExpandedFredholm.nuclear_projected_head_det,
      `UV.ExpandedFredholm.nuclear_projected_det_eq_section,
      `UV.ExpandedFredholm.nuclear_basis_section_det_tendsto,
      `UV.ExpandedFredholm.nuclear_det_congr_operator,
      `UV.ExpandedFredholm.dirac_gamma5_diagonal,
      `UV.ExpandedFredholm.dirac_gamma5_isHermitian,
      `UV.ExpandedFredholm.dirac_gamma5_square,
      `UV.ExpandedFredholm.dirac_gamma5_anticommutes,
      `UV.ExpandedFredholm.dirac_gamma5_slash_anticommutes,
      `UV.ExpandedFredholm.dirac_gamma5_slash_conjugacy,
      `UV.ExpandedFredholm.free_dirac_numerator_adjoint,
      `UV.ExpandedFredholm.dirac_gamma5_numerator_conjugacy,
      `UV.ExpandedFredholm.dirac_gamma5_propagator_adjoint,
      `UV.ExpandedFredholm.dirac_chirality_fiber_square,
      `UV.ExpandedFredholm.dirac_chirality_fiber_adjoint,
      `UV.ExpandedFredholm.dirac_chirality_fiber_norm,
      `UV.ExpandedFredholm.free_dirac_inverse_fiber_chirality,
      `UV.ExpandedFredholm.dirac_chirality_apply,
      `UV.ExpandedFredholm.dirac_chirality_square,
      `UV.ExpandedFredholm.dirac_chirality_adjoint,
      `UV.ExpandedFredholm.free_dirac_inverse_chirality,
      `UV.ExpandedFredholm.relative_dirac_chirality,
      `UV.ExpandedFredholm.relative_dirac_adjoint,
      `UV.ExpandedFredholm.nuclear_rank_one_adjoint,
      `UV.ExpandedFredholm.nuclear_operator_adjoint,
      `UV.ExpandedFredholm.nuclear_operator_map_left,
      `UV.ExpandedFredholm.nuclear_operator_map_right,
      `UV.ExpandedFredholm.nuclear_operator_chirality,
      `UV.ExpandedFredholm.dirac_nuclear_det_differentiable,
      `UV.ExpandedFredholm.dirac_nuclear_det_zero,
      `UV.ExpandedFredholm.dirac_nuclear_det_real_charge_ne_zero,
      `UV.ExpandedFredholm.dirac_nuclear_det_conj,
      `UV.ExpandedFredholm.dirac_nuclear_det_im_zero,
      `UV.ExpandedFredholm.dirac_nuclear_det_re_pos]
  for n in roots do
    unless env.contains n do throwError "Missing compiled declaration {n}"
  let names := env.constants.toList.filterMap fun (n, _) =>
    if (`UV.ExpandedFredholm).isPrefixOf n || (`UV.SectorPlane).isPrefixOf n ||
        n.toString.startsWith "_private.UV.ExpandedFredholm" then some n else none
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let action : Lean.CollectAxioms.M Unit := do
    for n in names do Lean.CollectAxioms.collect n
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless allowed.contains ax do throwError "Forbidden axiom {ax} in Fredholm namespace"
  Lean.logInfo m!"Fredholm Dirac root inventory passed: {roots.size} declarations"
  Lean.logInfo m!"Fredholm actual Dirac completion audit passed: {names.length} declarations; axioms {state.axioms.toList}"
