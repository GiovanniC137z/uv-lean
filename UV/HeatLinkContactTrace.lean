import UV.WilsonChargeDetLower
import UV.ZeroSkewSections

/-! Control the regularization cross trace after scaling the two factors in opposite directions. This saves a full power of the background norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.WilsonCharge
open Matrix
open UV.CellSpectrum
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

open private product_trace_lower from UV.WilsonChargeDetLower

omit [DecidableEq I] in
theorem square_scale (A : Matrix I I ℂ) (r : ℝ) :
    squareSum (r • A) = r^2*squareSum A := by
  simp only [squareSum,Matrix.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Finset.mul_sum]

omit [DecidableEq I] in
theorem trace_lower (A W : Matrix I I ℂ) {r : ℝ} (h : 0 < r)
    (a : r^2 * squareSum A ≤ 1) (w : squareSum W ≤ r^2) :
    -1 ≤ (A*W).trace.re := by
  have c : r⁻¹^2 * squareSum W ≤ 1 := by
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
    exact w
  have u := product_trace_lower (r • A) (r⁻¹ • W)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ h.ne',one_smul,
    square_scale,square_scale] at u
  linarith only [u,a,c]

theorem perturb (A D : Matrix I I ℂ) (ha : Aᴴ = -A)
    {r : ℝ} (h : 0 < r) (u : r ≤ 1) (a : r^2 * squareSum A ≤ 1) (d : squareSum D ≤ r^2) :
    ‖regularizedDet (A+D)‖ ≤ Real.exp 2 * ‖regularizedDet A‖ := by
  obtain ⟨unit,con⟩ := shifted_matrix A ha
  let W := (1+A)⁻¹*D
  have l : squareSum W ≤ r^2 := by
    have n : 0≤squareSum D :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine (square_product_le _ _).trans ?_
    simpa using mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) con 2) d n (by norm_num)
  have s : A+W+A*W=A+D := by
    rw [add_assoc,←one_add_mul]
    unfold W
    rw [←Matrix.mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit),Matrix.one_mul]
  have j := congrArg norm (regularized_det_product A W)
  rw [s,norm_mul,norm_mul,Complex.norm_exp] at j
  have g : ‖regularizedDet W‖ ≤ Real.exp 1 := by
    apply (regularized_det_bound W).trans
    exact Real.exp_le_exp.mpr (by nlinarith only [l,h,u])
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-1))
  calc
    _ ≤ ‖regularizedDet (A+D)‖*Real.exp (A*W).trace.re :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (trace_lower A W h a l)) (norm_nonneg _)
    _ = ‖regularizedDet A‖*‖regularizedDet W‖ := j.symm
    _ ≤ ‖regularizedDet A‖*Real.exp 1 := mul_le_mul_of_nonneg_left g (norm_nonneg _)
    _ = _ := by rw [mul_comm (Real.exp 2),mul_assoc,←Real.exp_add];norm_num


end UV.SlabPhoton.Contact
