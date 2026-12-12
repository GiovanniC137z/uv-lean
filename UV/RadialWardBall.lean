import UV.RadialWardUniform
import UV.GlobalConvergence

/-! Integrating a uniform angular expansion in four dimensions.
The singular error is integrable at the origin and scales quadratically. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

open Metric

def model (L : DiracMomentum → ℝ) (k : DiracMomentum) :=
  L (‖k‖⁻¹ • k) / ‖k‖

theorem inverse_square_integrable (R : ℝ) :
    IntegrableOn (fun k : DiracMomentum => (‖k‖^2)⁻¹) (ball 0 R) := by
  have h := (massless_gaussian_integrable (d := 0) le_rfl zero_lt_one).const_mul (exp (R^2))
  apply h.integrableOn.mono' ((measurable_norm.pow_const 2).inv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
  have hb : ‖k‖ ≤ R := le_of_lt (by simpa using hk)
  have hc : 1 ≤ exp (R^2) * exp (-‖k‖^2) := by
    rw [←exp_add]
    exact Real.one_le_exp (by linarith [pow_le_pow_left₀ (norm_nonneg k) hb 2])
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [zero_sub,Real.rpow_neg (norm_nonneg k),Real.rpow_two,neg_mul,one_mul]
  convert le_mul_of_one_le_right (by positivity : 0 ≤ (‖k‖^2)⁻¹) hc using 1
  ring

theorem ball_rescale (f : DiracMomentum → ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ x in ball (0:DiracMomentum) R, f x) =
      R^4 * ∫ x in ball (0:DiracMomentum) 1, f (R • x) := by
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  have he : (ball (0:DiracMomentum) 1).indicator (fun x => f (R • x)) =
      fun x => (ball (0:DiracMomentum) R).indicator f (R • x) := by
    funext x
    have h : (R • x) ∈ ball (0:DiracMomentum) R ↔ x ∈ ball (0:DiracMomentum) 1 := by
      simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
      simpa using (mul_lt_mul_iff_right₀ hr (b := ‖x‖) (c := 1))
    simp [indicator,h]
  rw [he,Measure.integral_comp_smul_of_nonneg volume _ R (hR := hr.le),
    finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

theorem model_rescale (L : DiracMomentum → ℝ) {R : ℝ} (hr : 0 < R) :
    (∫ x in ball (0:DiracMomentum) R, model L x) =
      R^3 * ∫ x in ball (0:DiracMomentum) 1, model L x := by
  have he (x : DiracMomentum) : model L (R • x) = R⁻¹ * model L x := by
    simp only [model,norm_smul,Real.norm_of_nonneg hr.le,mul_inv_rev,←mul_smul,
      mul_assoc,inv_mul_cancel₀ hr.ne',mul_one,div_eq_mul_inv]
    ring
  rw [ball_rescale _ hr]
  simp_rw [he,integral_const_mul]
  field_simp

theorem inverse_square_rescale {R : ℝ} (hr : 0 < R) :
    (∫ x in ball (0:DiracMomentum) R, (‖x‖^2)⁻¹) =
      R^2 * ∫ x in ball (0:DiracMomentum) 1, (‖x‖^2)⁻¹ := by
  rw [ball_rescale _ hr]
  simp_rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow,mul_inv,integral_const_mul]
  field_simp

end UV.SectorPlane.RadialWard
