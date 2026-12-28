import UV.PairDiracRectangle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Five fixed resolvents buy one integrable charged tail in dimension
four. The price on each horizontal contour is a polynomial times a
Gaussian, uniformly in the real spectral variable. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def weight (z : ℂ) := (Complex.I-z)^5*Complex.exp (-(z^2))
def costR (x : ℝ) := (10:ℝ)^5*Real.exp 1*Real.exp (-(1/2)*x^2)

theorem costR_int : Integrable costR :=
  (integrable_exp_neg_mul_sq (by norm_num : 0<(1/2:ℝ))).const_mul _

theorem costR_pos (x : ℝ) : 0 ≤ costR x := by unfold costR;positivity

theorem weight_bound (z : ℂ) (hz : z ∈ band) : ‖weight z‖≤costR z.re := by
  have hm : |z.im|≤1 := hz
  have hp : ‖Complex.I-z‖ ≤ 10*Real.exp (z.re^2/10) := by
    have hr := norm_le_abs_re_add_abs_im z
    have hh := Real.add_one_le_exp (z.re^2/10)
    apply (norm_sub_le Complex.I z).trans
    rw [norm_I]
    nlinarith [sq_nonneg (|z.re|-1),sq_abs z.re]
  have he : (-(z^2)).re≤1-z.re^2 := by
    simp only [pow_two,neg_re,mul_re]
    nlinarith [abs_le.mp hm |>.1,abs_le.mp hm |>.2]
  rw [weight,norm_mul,norm_pow,norm_exp]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp 5)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,costR,mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  norm_num
  ring_nf

theorem weight_frame : Frame weight := by
  refine ⟨(show Differentiable ℂ weight by unfold weight;fun_prop).differentiableOn,
    10^5*Real.exp 1,?_⟩
  intro z hz
  apply (weight_bound z hz).trans
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
    nlinarith [sq_nonneg z.re]))

end UV.PairPlane.Diagonal
