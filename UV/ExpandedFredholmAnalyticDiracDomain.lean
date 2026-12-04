import UV.CliffordWard
import UV.ExpandedFredholmAnalyticInjective
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual free Euclidean Dirac operator on Fourier spinors.

The symbol and its inverse are the explicit four-component matrices from
`CliffordWard`. Their mass identity gives a uniform inverse bound, hence
an actual bounded inverse multiplier on the whole Fourier Hilbert space.
Its range belongs to the maximal symbol domain, which is defined here as
a submodule rather than supplied as a premise.

For a bounded symmetric interaction and real electric charge, a kernel
vector of the relative operator is reconstructed in that domain. The
positive mass identity then proves injectivity. Identifying a physical
Maxwell random interaction, its nuclear representation, and its partition
function remains separate from this domain argument.
-/

noncomputable section
open scoped InnerProductSpace ENNReal

namespace UV.ExpandedFredholm

abbrev DiracSpinor := EuclideanSpace ℂ (Fin 4)

def freeDiracFiber (m : ℝ) (k : DiracMomentum) : DiracSpinor →L[ℂ] DiracSpinor :=
  Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (freeDiracSymbol m k)

def freeDiracInverseFiber (m : ℝ) (k : DiracMomentum) :
    DiracSpinor →L[ℂ] DiracSpinor :=
  Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (freeDiracPropagator m k)

/-- The actual Euclidean slash matrix is Hermitian for real momentum. -/
theorem dirac_slash_isHermitian (k : DiracMomentum) : Matrix.IsHermitian (diracSlash k) := by
  change (diracSlash k).conjTranspose = diracSlash k
  simp only [diracSlash, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [(euclideanGamma_isHermitian i).eq]
  simp

/-- The real part of the free Dirac quadratic form is exactly its
positive mass contribution, with no momentum-dependent error. -/
theorem free_dirac_fiber_mass (m : ℝ) (k : DiracMomentum) (x : DiracSpinor) :
    (inner ℂ x (freeDiracFiber m k x)).re = m * ‖x‖ ^ 2 := by
  have hi : (inner ℂ x (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (diracSlash k) x)).im = 0 :=
    (Matrix.isHermitian_iff_isSymmetric.mp (dirac_slash_isHermitian k)).im_inner_self_apply x
  have hsq : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  simp only [freeDiracFiber, freeDiracSymbol, map_add, map_smul, map_one,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
  simp [Complex.mul_re, hi, hsq]

theorem free_dirac_fiber_mul_inverse {m : ℝ} (hm : 0 < m) (k : DiracMomentum) :
    freeDiracFiber m k * freeDiracInverseFiber m k = 1 := by
  simpa only [freeDiracFiber, freeDiracInverseFiber, map_mul, map_one] using
    congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
      (freeDiracSymbol_mul_propagator hm k)

theorem free_dirac_inverse_fiber_mul_symbol {m : ℝ} (hm : 0 < m) (k : DiracMomentum) :
    freeDiracInverseFiber m k * freeDiracFiber m k = 1 := by
  simpa only [freeDiracFiber, freeDiracInverseFiber, map_mul, map_one] using
    congrArg (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ))
      (freeDiracPropagator_mul_symbol hm k)

theorem free_dirac_fiber_inverse_apply {m : ℝ} (hm : 0 < m) (k : DiracMomentum)
    (x : DiracSpinor) : freeDiracFiber m k (freeDiracInverseFiber m k x) = x := by
  change (freeDiracFiber m k * freeDiracInverseFiber m k) x = x
  rw [free_dirac_fiber_mul_inverse hm]
  rfl

theorem free_dirac_inverse_fiber_symbol_apply {m : ℝ} (hm : 0 < m)
    (k : DiracMomentum) (x : DiracSpinor) :
    freeDiracInverseFiber m k (freeDiracFiber m k x) = x := by
  change (freeDiracInverseFiber m k * freeDiracFiber m k) x = x
  rw [free_dirac_inverse_fiber_mul_symbol hm]
  rfl

/-- The canonical free inverse has a bound uniform in every momentum.
This follows from the actual mass identity and Cauchy--Schwarz. -/
theorem free_dirac_inverse_fiber_norm_le {m : ℝ} (hm : 0 < m)
    (k : DiracMomentum) (x : DiracSpinor) :
    ‖freeDiracInverseFiber m k x‖ ≤ m⁻¹ * ‖x‖ := by
  let y := freeDiracInverseFiber m k x
  have hmass : (inner ℂ y x).re = m * ‖y‖ ^ 2 := by
    simpa only [y, free_dirac_fiber_inverse_apply hm] using free_dirac_fiber_mass m k y
  have hcs := re_inner_le_norm (𝕜 := ℂ) y x
  change (inner ℂ y x).re ≤ ‖y‖ * ‖x‖ at hcs
  by_cases hy : ‖y‖ = 0
  · change ‖y‖ ≤ m⁻¹ * ‖x‖
    rw [hy]
    positivity
  have hyp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  have hmul : ‖y‖ * (m * ‖y‖) ≤ ‖y‖ * ‖x‖ := by
    nlinarith only [hmass, hcs]
  have hbound : m * ‖y‖ ≤ ‖x‖ := (mul_le_mul_iff_right₀ hyp).mp hmul
  change ‖y‖ ≤ m⁻¹ * ‖x‖
  calc
    ‖y‖ ≤ ‖x‖ / m := (le_div_iff₀ hm).mpr (by nlinarith only [hbound])
    _ = m⁻¹ * ‖x‖ := by ring

abbrev DiracFourierSpace (I : Type*) := lp (fun _ : I => DiracSpinor) 2

variable {I : Type*}

private theorem dirac_fourier_norm_sq (x : DiracFourierSpace I) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem dirac_inverse_coordinate_square {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (x : DiracFourierSpace I) (i : I) :
    ‖freeDiracInverseFiber m (q i) (x i)‖ ^ 2 ≤ (m⁻¹) ^ 2 * ‖x i‖ ^ 2 := by
  simpa only [mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (free_dirac_inverse_fiber_norm_le hm (q i) (x i)) 2

private theorem dirac_inverse_sequence_mem {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (x : DiracFourierSpace I) :
    Memℓp (fun i => freeDiracInverseFiber m (q i) (x i)) 2 := by
  apply memℓp_gen
  have hs : Summable (fun i => ‖x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Summable.of_nonneg_of_le (fun i => sq_nonneg ‖freeDiracInverseFiber m (q i) (x i)‖)
      (dirac_inverse_coordinate_square hm q x) (hs.mul_left ((m⁻¹) ^ 2))

private def freeDiracInverseLinear {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum) :
    DiracFourierSpace I →ₗ[ℂ] DiracFourierSpace I where
  toFun x := ⟨fun i => freeDiracInverseFiber m (q i) (x i), dirac_inverse_sequence_mem hm q x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change freeDiracInverseFiber m (q i) (x i + y i) = _
    exact map_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change freeDiracInverseFiber m (q i) (c • x i) = _
    exact map_smul _ _ _

private theorem freeDiracInverseLinear_norm {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (x : DiracFourierSpace I) :
    ‖freeDiracInverseLinear hm q x‖ ≤ m⁻¹ * ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (by positivity)
  intro s
  have hs := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  calc
    ∑ i ∈ s, ‖(freeDiracInverseLinear hm q x) i‖ ^ 2 ≤
        ∑ i ∈ s, (m⁻¹) ^ 2 * ‖x i‖ ^ 2 := by
      exact Finset.sum_le_sum (fun i _ => dirac_inverse_coordinate_square hm q x i)
    _ = (m⁻¹) ^ 2 * ∑ i ∈ s, ‖x i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (m⁻¹) ^ 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = (m⁻¹ * ‖x‖) ^ 2 := (mul_pow _ _ _).symm

/-- The actual bounded Fourier inverse on the whole Hilbert space. -/
def freeDiracInverse {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum) :
    DiracFourierSpace I →L[ℂ] DiracFourierSpace I :=
  (freeDiracInverseLinear hm q).mkContinuous m⁻¹ (freeDiracInverseLinear_norm hm q)

theorem free_dirac_inverse_apply {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum)
    (x : DiracFourierSpace I) (i : I) :
    freeDiracInverse hm q x i = freeDiracInverseFiber m (q i) (x i) := rfl

theorem free_dirac_inverse_norm_le {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum)
    (x : DiracFourierSpace I) : ‖freeDiracInverse hm q x‖ ≤ m⁻¹ * ‖x‖ :=
  freeDiracInverseLinear_norm hm q x

private def freeDiracSymbolSequence (m : ℝ) (q : I → DiracMomentum) :
    DiracFourierSpace I →ₗ[ℂ] PreLp (fun _ : I => DiracSpinor) where
  toFun x i := freeDiracFiber m (q i) (x i)
  map_add' x y := by
    funext i
    change freeDiracFiber m (q i) (x i + y i) = _
    exact map_add _ _ _
  map_smul' c x := by
    funext i
    change freeDiracFiber m (q i) (c • x i) = _
    exact map_smul _ _ _

/-- The maximal Fourier-symbol domain: the actual symbol-applied
sequence must again be square-summable. -/
def freeDiracDomain (m : ℝ) (q : I → DiracMomentum) : Submodule ℂ (DiracFourierSpace I) :=
  (lpSubmodule ℂ (fun _ : I => DiracSpinor) 2).comap (freeDiracSymbolSequence m q)

/-- The actual unbounded free Dirac operator, with its domain bundled. -/
def freeDiracApply (m : ℝ) (q : I → DiracMomentum) :
    freeDiracDomain m q →ₗ[ℂ] DiracFourierSpace I where
  toFun x := ⟨fun i => freeDiracFiber m (q i) ((x : DiracFourierSpace I) i), x.property⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change freeDiracFiber m (q i) ((x : DiracFourierSpace I) i + (y : DiracFourierSpace I) i) = _
    exact map_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change freeDiracFiber m (q i) (c • (x : DiracFourierSpace I) i) = _
    exact map_smul _ _ _

theorem free_dirac_apply_apply (m : ℝ) (q : I → DiracMomentum)
    (x : freeDiracDomain m q) (i : I) :
    freeDiracApply m q x i = freeDiracFiber m (q i) ((x : DiracFourierSpace I) i) := rfl

/-- Domain membership of the inverse is proved from the actual fiber
identity for every Hilbert-space input. -/
theorem free_dirac_inverse_mem_domain {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (f : DiracFourierSpace I) :
    freeDiracInverse hm q f ∈ freeDiracDomain m q := by
  change Memℓp (fun i => freeDiracFiber m (q i) (freeDiracInverse hm q f i)) 2
  simpa only [free_dirac_inverse_apply, free_dirac_fiber_inverse_apply hm] using lp.memℓp f

theorem free_dirac_apply_inverse {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (f : DiracFourierSpace I) :
    freeDiracApply m q ⟨freeDiracInverse hm q f, free_dirac_inverse_mem_domain hm q f⟩ = f := by
  apply lp.ext
  funext i
  exact free_dirac_fiber_inverse_apply hm (q i) (f i)

theorem free_dirac_inverse_apply_domain {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (x : freeDiracDomain m q) :
    freeDiracInverse hm q (freeDiracApply m q x) = (x : DiracFourierSpace I) := by
  apply lp.ext
  funext i
  exact free_dirac_inverse_fiber_symbol_apply hm (q i) ((x : DiracFourierSpace I) i)

/-- The exact massive quadratic-form identity on the full symbol domain. -/
theorem free_dirac_domain_mass (m : ℝ) (q : I → DiracMomentum)
    (x : freeDiracDomain m q) :
    (inner ℂ (x : DiracFourierSpace I) (freeDiracApply m q x)).re =
      m * ‖(x : DiracFourierSpace I)‖ ^ 2 := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) _ _)]
  calc
    ∑' i, (inner ℂ ((x : DiracFourierSpace I) i) (freeDiracApply m q x i)).re =
        ∑' i, m * ‖(x : DiracFourierSpace I) i‖ ^ 2 := by
      exact tsum_congr (fun i => free_dirac_fiber_mass m (q i) ((x : DiracFourierSpace I) i))
    _ = m * ‖(x : DiracFourierSpace I)‖ ^ 2 := by
      rw [tsum_mul_left, ← dirac_fourier_norm_sq]

/-- The relative operator for a bounded interaction on Fourier spinors. -/
def relativeDirac {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum)
    (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I) (e : ℝ) :
    DiracFourierSpace I →L[ℂ] DiracFourierSpace I :=
  1 + (Complex.I * (e : ℂ)) • (freeDiracInverse hm q).comp B

theorem relative_dirac_kernel_representation {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (e : ℝ) {x : DiracFourierSpace I} (hx : relativeDirac hm q B e x = 0) :
    x = freeDiracInverse hm q ((-(Complex.I * (e : ℂ))) • B x) := by
  have h : x + (Complex.I * (e : ℂ)) • freeDiracInverse hm q (B x) = 0 := hx
  rw [map_smul, neg_smul]
  exact eq_neg_iff_add_eq_zero.mpr h

/-- A relative kernel equation on all of l2 reconstructs the actual
unbounded Dirac domain; membership is not assumed. -/
theorem relative_dirac_kernel_mem_domain {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (e : ℝ) {x : DiracFourierSpace I} (hx : relativeDirac hm q B e x = 0) :
    x ∈ freeDiracDomain m q := by
  rw [relative_dirac_kernel_representation hm q B e hx]
  exact free_dirac_inverse_mem_domain hm q _

theorem relative_dirac_kernel_domain_apply {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (e : ℝ) {x : DiracFourierSpace I} (hx : relativeDirac hm q B e x = 0) :
    freeDiracApply m q ⟨x, relative_dirac_kernel_mem_domain hm q B e hx⟩ =
      (-(Complex.I * (e : ℂ))) • B x := by
  apply lp.ext
  funext i
  change freeDiracFiber m (q i) (x i) = _
  have h := congrArg (fun f : DiracFourierSpace I => f i)
    (relative_dirac_kernel_representation hm q B e hx)
  change x i = (freeDiracInverse hm q ((-(Complex.I * (e : ℂ))) • B x)) i at h
  rw [h, free_dirac_inverse_apply, free_dirac_fiber_inverse_apply hm]

/-- The actual positive mass identity rules out every nonzero real-charge
relative kernel vector for a bounded symmetric interaction. -/
theorem relative_dirac_kernel_eq_zero {m : ℝ} (hm : 0 < m)
    (q : I → DiracMomentum) (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (hB : B.toLinearMap.IsSymmetric) (e : ℝ) {x : DiracFourierSpace I}
    (hx : relativeDirac hm q B e x = 0) : x = 0 := by
  have hmass := free_dirac_domain_mass m q
    ⟨x, relative_dirac_kernel_mem_domain hm q B e hx⟩
  change (inner ℂ x (freeDiracApply m q
    ⟨x, relative_dirac_kernel_mem_domain hm q B e hx⟩)).re = m * ‖x‖ ^ 2 at hmass
  rw [relative_dirac_kernel_domain_apply hm q B e hx] at hmass
  have hi : (inner ℂ x (B x)).im = 0 := hB.im_inner_self_apply x
  have hre : (inner ℂ x ((-(Complex.I * (e : ℂ))) • B x)).re = 0 := by
    simp [inner_smul_right, Complex.mul_re, Complex.mul_im, hi]
  rw [hre] at hmass
  have hsq : ‖x‖ ^ 2 = 0 := (mul_eq_zero.mp hmass.symm).resolve_left (ne_of_gt hm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem relative_dirac_injective {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum)
    (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (hB : B.toLinearMap.IsSymmetric) (e : ℝ) :
    Function.Injective (relativeDirac hm q B e) := by
  intro x y hxy
  have h : relativeDirac hm q B e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (relative_dirac_kernel_eq_zero hm q B hB e h)

/-- Once a summable nuclear family is identified with this actual
relative interaction, the ordinary Fredholm determinant cannot vanish.
The representation identity is explicit and remains a physical obligation. -/
theorem dirac_nuclear_det_ne_zero {J : Type*} [DecidableEq J]
    {m : ℝ} (hm : 0 < m) (q : I → DiracMomentum)
    (B : DiracFourierSpace I →L[ℂ] DiracFourierSpace I)
    (hB : B.toLinearMap.IsSymmetric) (e : ℝ) (v u : J → DiracFourierSpace I)
    (hs : Summable (fun j => ‖v j‖ * ‖u j‖))
    (hrep : nuclearOperator v u =
      -((Complex.I * (e : ℂ)) • (freeDiracInverse hm q).comp B)) :
    SectorPlane.schurNuclearDet v u ≠ 0 := by
  apply nuclear_det_ne_zero_of_injective v u hs
  have heq : (fun x : DiracFourierSpace I => x - nuclearOperator v u x) =
      (relativeDirac hm q B e : DiracFourierSpace I → DiracFourierSpace I) := by
    funext x
    simp only [hrep, relativeDirac, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, sub_neg_eq_add]
  rw [heq]
  exact relative_dirac_injective hm q B hB e

end UV.ExpandedFredholm
