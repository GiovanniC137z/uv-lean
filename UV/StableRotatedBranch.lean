import UV.StableDirectedBoundary
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Rotation of the actual principal square-root sheets to an analytic
right-half-plane numerator, for finite positive regulators. -/

noncomputable section
open Complex Set
open scoped Topology
namespace UV

theorem principalSqrt_neg_upper {z : ℂ} (hz : 0 < z.im) :
    principalSqrt (-z) = -I * principalSqrt z := by
  apply Complex.ext
  · simp only [principalSqrt_re, norm_neg, Complex.neg_re, Complex.mul_re,
      Complex.neg_im, Complex.I_im, Complex.neg_re, Complex.I_re, neg_zero,
      zero_mul, neg_one_mul, sub_neg_eq_add, zero_add]
    exact (Complex.cpow_inv_two_im_eq_sqrt hz.le).symm
  · have hi : (-z).im < 0 := by simpa using neg_neg_of_pos hz
    change ((-z) ^ (2⁻¹ : ℂ)).im = _
    rw [Complex.cpow_inv_two_im_eq_neg_sqrt hi]
    simp only [principalSqrt_re, norm_neg, Complex.neg_re, sub_neg_eq_add,
      Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
      Complex.neg_im, Complex.I_im, neg_one_mul, zero_add]

theorem principalSqrt_neg_lower {z : ℂ} (hz : z.im < 0) :
    principalSqrt (-z) = I * principalSqrt z := by
  apply Complex.ext
  · simp only [principalSqrt_re, norm_neg, Complex.neg_re, Complex.mul_re,
      Complex.I_im, Complex.I_re, zero_mul, one_mul, zero_sub]
    rw [show (principalSqrt z).im = -Real.sqrt ((‖z‖ - z.re) / 2) from
      Complex.cpow_inv_two_im_eq_neg_sqrt hz, neg_neg]
    congr 1
  · have hi : 0 ≤ (-z).im := by simpa using (neg_pos.mpr hz).le
    change ((-z) ^ (2⁻¹ : ℂ)).im = _
    rw [Complex.cpow_inv_two_im_eq_sqrt hi]
    simp only [norm_neg, Complex.neg_re, sub_neg_eq_add, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, principalSqrt_re]

def stableRotatedNumerator (a η : ℝ) (z : ℂ) : ℂ :=
  exp (I * (η * a : ℝ) * principalSqrt z)

theorem stableRotatedNumerator_analytic (a η : ℝ) :
    AnalyticOnNhd ℂ (stableRotatedNumerator a η) {z : ℂ | 0 < z.re} := by
  have hconst : AnalyticOnNhd ℂ (fun _z : ℂ => I * (η * a : ℝ)) {z : ℂ | 0 < z.re} :=
    analyticOnNhd_const
  exact (hconst.mul principalSqrt_analyticOnNhd_rightHalfPlane).cexp

theorem stable_regulated_numerator_rotated (a s : ℝ) {η ε : ℝ}
    (hη : η ^ 2 = 1) (hε : 0 < ε) :
    exp (-(a : ℂ) * principalSqrt (-((s : ℂ) + I * (η * ε : ℝ)))) =
      stableRotatedNumerator a η ((s : ℂ) + I * (η * ε : ℝ)) := by
  rcases sq_eq_one_iff.mp hη with h | h
  · subst η
    have hz : 0 < ((s : ℂ) + I * ((1 : ℝ) * ε : ℝ)).im := by simpa using hε
    rw [principalSqrt_neg_upper hz]
    unfold stableRotatedNumerator
    congr 1
    push_cast
    ring
  · subst η
    have hz : ((s : ℂ) + I * ((-1 : ℝ) * ε : ℝ)).im < 0 := by simpa using neg_neg_of_pos hε
    rw [principalSqrt_neg_lower hz]
    unfold stableRotatedNumerator
    congr 1
    push_cast
    ring

theorem stableRotatedNumerator_real_phase (a : ℝ) {η s : ℝ}
    (hη : η ^ 2 = 1) (hs : 0 ≤ s) :
    stableRotatedNumerator a η (s : ℂ) =
      (Real.cos (a * Real.sqrt s) : ℂ) + I * (η * Real.sin (a * Real.sqrt s) : ℝ) := by
  unfold stableRotatedNumerator
  rw [principalSqrt_ofReal hs]
  have he : I * (η * a : ℝ) * (Real.sqrt s : ℂ) = I * (η * a * Real.sqrt s : ℝ) := by
    push_cast
    ring
  rw [he, stable_half_coefficient_phase a s hη]

end UV
