import UV.GeneralQED
import UV.DepthAsymptotics
import UV.SchwingerParameterIntegral

noncomputable section
namespace UV
open MeasureTheory Set Real

theorem marginal_first_moment {γ : ℝ} (hγ : 1 < γ) :
    IntegrableOn (fun y : ℝ => 2*y*(1+y)^(-2*γ)) (Ioi 0) := by
  apply ((shifted_rpow_Ioi_integrable (γ:=2*γ-1) (by linarith)
    (show (0:ℝ)<1 by norm_num)).const_mul 2).mono'
  · exact (by fun_prop : Measurable (fun y : ℝ => 2*y*(1+y)^(-2*γ))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  change 0<y at hy
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),show -(2*γ-1)=1+(-2*γ) by ring,
    Real.rpow_add (by positivity),Real.rpow_one,←mul_assoc,add_comm y]
  gcongr
  linarith

theorem marginal_scaled (γ : ℝ) {A : ℝ} (h : 0<A) :
    (∫ t in Ioi (0:ℝ), A^2*(1+A*√t)^(-2*γ)) =
      ∫ y in Ioi (0:ℝ), 2*y*(1+y)^(-2*γ) := by
  rw [← integral_square_substitution]
  have e := radial_integral_scale (-2) h (fun r => 2*(1+A*r)^(-2*γ))
  norm_num [show (-2:ℝ)+4=2 by norm_num,show (-2:ℝ)+3=1 by norm_num,
    Real.rpow_two,mul_inv_cancel_left₀ h.ne'] at e
  rw [← integral_const_mul] at e
  refine Eq.trans ?_ (e.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [sqrt_sq (le_of_lt hr)]
    ring_nf
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only
    ring_nf

theorem marginal_bound {γ A : ℝ} (h : 0≤A) :
    (∫ t in Ioi (0:ℝ), A^2*(1+A*√t)^(-2*γ)) ≤
      ∫ y in Ioi (0:ℝ), 2*y*(1+y)^(-2*γ) := by
  rcases h.eq_or_lt with h|h
  · subst A
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,integral_zero]
    apply setIntegral_nonneg measurableSet_Ioi
    intro y hy
    change 0<y at hy
    positivity
  exact (marginal_scaled γ h).le
end UV
