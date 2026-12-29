import UV.PhotonLimitToeplitz
import UV.PhotonLimitAbel

/-! Absolute Fubini control of the Abel transform and the exact mixed resolvent formula. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


open UV.RadialLight.Transfer

variable {a:ℝ} (p:0<a) (μ:Measure ℝ) [IsFiniteMeasure μ] (s:∀ᵐ E ∂μ,0≤E)
def pulse (ω a E t:ℝ):=cos (ω*t)*exp (-t*(E+a))
def value (ω E:ℝ):=E/(ω^2+E^2)
include p s
theorem pulse_int (ω:ℝ):Integrable (Function.uncurry (pulse ω a))
    (μ.prod (volume.restrict (Ioi (0:ℝ)))):=by
  have c:Continuous (Function.uncurry (pulse ω a)):=by unfold Function.uncurry pulse;fun_prop
  rw [integrable_prod_iff c.aestronglyMeasurable]
  constructor
  · filter_upwards [s] with E b
    exact (cos_decay p (le_add_of_nonneg_left b) ω).1
  refine (integrable_const a⁻¹).mono' c.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards [s] with E b
  rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
  exact (cos_decay p (le_add_of_nonneg_left b) ω).2

theorem mixed {F:ℝ→ℝ} (e:∀ t,0≤t→lap μ t=F t) (ω:ℝ):
    abel a (modulate F ω)=∫ E,value ω (E+a) ∂μ:=by
  have q:=integral_integral_swap (f:=pulse ω a) (pulse_int p μ s ω)
  calc
    _=∫ t in Ioi (0:ℝ),∫ E,pulse ω a E t ∂μ:=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t b
      rw [modulate,←e t (le_of_lt b),lap,←integral_const_mul,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with E
      unfold pulse
      rw [show -t*(E+a)= -a*t+-E*t by ring,exp_add]
      ring
    _=_:=by
      rw [←q]
      apply integral_congr_ae
      filter_upwards [s] with E b
      exact cosine (add_pos_of_nonneg_of_pos b p) ω

omit s p in
theorem v_bound {ω:ℝ} (w:0<ω) {E:ℝ} (u:0≤E):‖value ω E‖≤1/ω:=by
  rw [value,Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) w]
  nlinarith [sq_nonneg (E-ω)]

end Spectral
end UV.PhotonLimit
