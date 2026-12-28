import UV.ZeroCollarComparison
import UV.ZeroCollarRectangle

/-! Interpolate the uniform radial bracketing error with a Gaussian envelope. Unlike a constant in angular momentum, this estimate can be summed absolutely. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

open UV.ContinueNormalHolonomy

variable {s x : ℝ} (S : Family)

theorem heat_ceiling (hs : 0<s) (hu : s≤1) :
    s^4*heat S (s^8) 0≤10 := by
  have h := (abs_le.mp (close S hs hu 0 le_rfl)).2
  rw [scaled,approx,proxy_zero,free_scale hs] at h
  have he : s*(s^3*(constant/s^4))=constant := by field_simp
  have hw := mul_le_mul_of_nonneg_left h hs.le
  nlinarith only [he,hw,constant_bound,(show s^2≤1 from pow_le_one₀ hs.le hu)]

theorem both_decay (hs : 0<s) (hu : s≤1) (hx : 0≤x) :
    s^4*|heat S (s^8) x-proxy x (s^8)| ≤ 10*exp (-(s^8)*x) := by
  have ht : 0<s^8 := by positivity
  obtain ⟨hp,hb⟩ := proxy_bounds ht hx
  have h := heat_decay S ht le_rfl hx
  rw [sub_zero] at h
  rw [←abs_of_pos (pow_pos hs 4),←abs_mul,mul_sub,abs_le,abs_of_pos (pow_pos hs 4)]
  constructor
  · have hh : s^4*proxy x (s^8) ≤ 10*exp (-(s^8)*x) := by
      apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hs.le 4)).trans
      rw [←mul_assoc,free_scale hs,mul_div_cancel₀ _ (by positivity : s^4≠0)]
      exact mul_le_mul_of_nonneg_right (by linarith [constant_bound]) (exp_nonneg _)
    linarith only [hh,mul_nonneg (pow_nonneg hs.le 4) (heat_nn S (s^8) x)]
  apply (sub_le_self _ (mul_nonneg (pow_nonneg hs.le 4) hp)).trans
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hs.le 4)).trans
  rw [mul_comm (exp _) _,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (heat_ceiling S hs hu) (exp_nonneg _)

theorem envelope (hs : 0<s) (hu : s≤1) (hx : 0≤x) :
    s^3*|heat S (s^8) x-proxy x (s^8)| ≤ 10*exp (-(s^8/2)*x) := by
  have h := close S hs hu x hx
  rw [scaled,approx,←mul_sub,abs_mul,abs_of_pos (pow_pos hs 3)] at h
  let d := |heat S (s^8) x-proxy x (s^8)|
  have h₁ : s^2*d≤9 := by
    apply le_of_mul_le_mul_left _ hs
    exact (show s*(s^2*d)=s^3*d by ring).trans_le (h.trans_eq (mul_comm _ _))
  have h₂ : s^4*d≤10*exp (-(s^8)*x) := both_decay S hs hu hx
  have hd : 0≤d := abs_nonneg _
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (10:ℝ),sq (exp _),←exp_add,show -(s^8/2)*x + -(s^8/2)*x = -(s^8)*x by ring]
  change (s^3*d)^2≤_
  nlinarith only [h₃,exp_pos (-(s^8)*x)]

theorem theta_budget (hs : 0<s) (hu : s≤1) :
    s^4*normalTheta (s^8/2) 0 ≤ 1+√(2*π) := by
  have h := (abs_le.mp (theta_rectangle (by positivity : 0<s^8/2))).2
  have he : s^4*√(π/(s^8/2))=√(2*π) := by
    rw [div_div_eq_mul_div,Real.sqrt_div (by positivity),show s^8=(s^4)^2 by ring,
      Real.sqrt_sq (by positivity),mul_comm π (2:ℝ)]
    field_simp
  linarith only [he,mul_le_mul_of_nonneg_left h (pow_nonneg hs.le 4),
    (show s^4≤1 from pow_le_one₀ hs.le hu)]

end UV.QuarticTrace