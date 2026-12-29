import UV.OpticalEndpointLightPosition

/-! For k>0 the readout coefficient is e√k dᵣ(k)/2 in the chosen number matrix. The square uses the actual instantaneous depth and contains the vacuum term. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
open UV.RadialPhoton

structure Depth (P:Measure Ω) where
  r:Ω→ℝ
  R:ℝ
  meas:Measurable r
  hit:∀ᵐ w ∂P,0<r w ∧ r w≤R

def gain (r e k:ℝ):ℝ:=e*√k/2*depthDifference r k
theorem gain_sq (r e:ℝ) {k:ℝ} (p:0<k):
    gain r e k^2=e^2*k/4*depthDifference r k^2:=by
  rw [gain,mul_pow,div_pow,mul_pow,sq_sqrt p.le]
  ring

namespace Depth
variable (R:Depth P)
theorem gain_meas (e k:ℝ):Measurable fun w=>gain (R.r w) e k:=by
  have m:=R.meas
  unfold gain depthDifference
  fun_prop

def ceiling (e k:ℝ):ℝ:=√(e^2*k/4*depthDelta R.R k)
theorem ceiling_sq (e:ℝ) {k:ℝ} (p:0<k):R.ceiling e k^2=e^2*k/4*depthDelta R.R k:=by
  exact sq_sqrt (by unfold depthDelta;positivity)

def probe (e k:ℝ) (p:0<k):Factor P where
  G w:=gain (R.r w) e k
  g:=R.gain_meas e k
  C:=R.ceiling e k
  bound:=by
    filter_upwards [R.hit] with w h
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp
    rw [sq_abs,gain_sq _ _ p]
    change _≤R.ceiling e k^2
    rw [R.ceiling_sq _ p]
    exact mul_le_mul_of_nonneg_left (depth_difference_bounds h.1.le h.2 p.le).2.2 (by positivity)
end Depth


end UV.RadialLight
