import UV.CriticalWilsonJointFrobenius

/-! Keep the free determinant in the estimate. The fixed probe border has no cross trace against the skew block. Only the moving increment has to shrink on the complex circle. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.WilsonCharge UV.CellSpectrum Matrix
open scoped Matrix.Norms.Frobenius
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

def overhead (r : ℝ) := exp ((r+1)^2 / 2 + 1)

theorem relative_price (A C D : Mat) (h : Aᴴ = -A) (hz : (A*C).trace = 0)
    (hc : A*C*A = 0) (hd : (1+‖A‖)*‖D‖ ≤ 1) {r : ℝ} (hr : ‖C‖ ≤ r) :
    ‖regularizedDet (A+(C+D))‖ ≤ ‖regularizedDet A‖ * overhead r := by
  let Y := (1+A)⁻¹*(C+D)
  have he : (1+A)*Y=C+D := by
    unfold Y
    rw [ ←Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (shifted_matrix A h).1), one_mul]
  have hn := mul_nonneg (norm_nonneg A) (norm_nonneg D)
  rw [add_mul,one_mul] at hd
  have hY : ‖Y‖ ≤ r+1 :=
    (shifted_contract A (C+D) h).trans
      ((norm_add_le _ _).trans (add_le_add hr ((le_add_of_nonneg_right hn).trans hd)))
  have hY' : ‖regularizedDet Y‖ ≤ exp ((r+1)^2 / 2) := by
    refine (regularized_det_bound Y).trans (Real.exp_le_exp.mpr ?_)
    rw [←frobenius_square]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hY 2) (by norm_num)
  have hTr : -1 ≤ (A * Y).trace.re := by
    have hu : ‖(A * Y).trace‖ ≤ 1 := by
      unfold Y
      rw [mul_add,mul_add,trace_add,mixed_trace A C h hz hc,zero_add]
      exact (pair_price _ _).trans ((mul_le_mul_of_nonneg_left
        (shifted_contract A D h) (norm_nonneg A)).trans
        ((le_add_of_nonneg_left (norm_nonneg D)).trans hd))
    exact (neg_le_neg hu).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  have hprod := congrArg norm (regularized_det_product A Y)
  rw [add_mul,one_mul] at he
  rw [add_assoc,he,norm_mul,norm_mul,Complex.norm_exp] at hprod
  apply le_of_mul_le_mul_right _ (exp_pos ((A * Y).trace.re))
  rw [←hprod,overhead,mul_assoc _ (exp _)]
  exact mul_le_mul_of_nonneg_left (hY'.trans (by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _)

end UV.CriticalWilson.Simultaneous
