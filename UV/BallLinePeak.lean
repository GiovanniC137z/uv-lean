import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import UV.ContinueFiveBallPoisson

noncomputable section
namespace UV.RestShell
open Set Metric Real MeasureTheory Filter
open scoped Topology


open private normal_unit_ball_volume from UV.ContinueFiveBallPoisson

theorem gamma_middle {x : ℝ} (hx : 0<x) :
    (Gamma (x+1/2))^2 ≤ x*(Gamma x)^2 := by
  have h := convexOn_log_Gamma.2 (show x∈Ioi (0:ℝ) from hx)
    (show x+1∈Ioi (0:ℝ) from by simp;linarith) (by norm_num : 0≤(1/2:ℝ))
    (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  simp only [Function.comp_apply,smul_eq_mul,show 1/2*x+1/2*(x+1)=x+1/2 by ring] at h
  have hg := Gamma_pos_of_pos hx
  apply (log_le_log_iff (by exact pow_pos (Gamma_pos_of_pos (by linarith)) 2) (by positivity)).mp
  rw [log_pow,log_mul hx.ne' (by positivity),log_pow]
  rw [Gamma_add_one hx.ne',log_mul hx.ne' hg.ne'] at h
  norm_num
  linarith

theorem volume_ratio (n : ℕ) :
    ((volume.real (ball (0:NormalBall (n+1+1)) 1))⁻¹ *
       volume.real (ball (0:NormalBall (n+1)) 1))^2 ≤ (((n+1:ℕ):ℝ)/2+1)/π := by
  let x : ℝ := ((n+1:ℕ):ℝ)/2+1
  have hx : 0<x := by unfold x;positivity
  have hg := Gamma_pos_of_pos hx
  have ht := Gamma_pos_of_pos (show 0<x+1/2 by positivity)
  have hp := sqrt_pos_of_pos pi_pos
  rw [normal_unit_ball_volume (n+1),normal_unit_ball_volume n,
    show ((n+1+1:ℕ):ℝ)/2+1=x+1/2 by unfold x;push_cast;ring,
    pow_succ _ (n+1)]
  change ((_ / Gamma (x+1/2))⁻¹ * (_ / Gamma x))^2 ≤ x/π
  rw [show ((√π^(n+1)*√π)/Gamma (x+1/2))⁻¹ * (√π^(n+1)/Gamma x) =
      Gamma (x+1/2)/(√π*Gamma x) by field_simp,
      div_pow,mul_pow,sq_sqrt pi_pos.le,div_le_div_iff₀ (by positivity) pi_pos]
  nlinarith only [mul_le_mul_of_nonneg_right (gamma_middle hx) pi_pos.le]

end UV.RestShell
