import UV.FurtherOpticalProjector
import UV.ContinueWilsonSpinRotation

/-! The two shifted propagators on the hidden charged line.
The common real insertion has conjugate Fourier coefficients at opposite
transfers. The leading minus of the determinant is outside this trace. -/
noncomputable section
namespace UV.HiddenRing
open Matrix
open scoped ComplexConjugate RealInnerProductSpace

theorem double_slash_trace (k p : OSFourSpace) :
    (diracSlash k * diracSlash p).trace = 4 * (⟪k,p⟫ : ℝ) := by
  have e := congrArg Matrix.trace (wilson_slash_anticommutator k p)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (diracSlash p), Matrix.trace_smul] at e
  norm_num [Matrix.trace_one] at e
  linear_combination e / 2

theorem shifted_trace (m : ℝ) (k p : OSFourSpace) :
    (freeDiracNumerator m k * freeDiracNumerator m p).trace =
      4 * ((m:ℂ)^2 - (⟪k,p⟫ : ℝ)) := by
  simp only [freeDiracNumerator,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    double_slash_trace,FurtherOptical.slash_trace_zero,smul_eq_mul]
  norm_num
  ring_nf
  simp [Complex.I_sq]

theorem insertion (m : ℝ) (k q : OSFourSpace) (c : ℂ) :
    ((c • freeDiracPropagator m k) * (conj c • freeDiracPropagator m (k+q))).trace =
      ((‖c‖^2 * (4 * (m^2 - ⟪k,k+q⟫)) /
          ((m^2+‖k‖^2)*(m^2+‖k+q‖^2)) : ℝ) : ℂ) := by
  simp only [freeDiracPropagator,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul,
    shifted_trace,smul_eq_mul]
  push_cast
  rw [← Complex.ofReal_pow ‖c‖ 2, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [mul_inv,div_eq_mul_inv]
  ring

end UV.HiddenRing
