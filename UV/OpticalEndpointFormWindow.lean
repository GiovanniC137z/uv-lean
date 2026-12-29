import UV.OpticalEndpointFormBlank

/-! A positive window of hopping strengths follows from the min–max inequality with one compact channel. The estimate covers both signs and needs no analytic perturbation assumption. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest
open Band


def window (b m t:ℝ):=min 1 ((m/2)/((b+m)/2+t))
variable {b m t g:ℝ}
theorem window_pos (u:0≤b) (v:0<m) (w:1≤t):0<window b m t:=by
  have h:0<t:=zero_lt_one.trans_le w
  unfold window
  positivity

theorem escape {x z q r:ℝ} (u:0≤b) (v:0<m) (w:1≤t) (h:|g|<window b m t)
    (a:0≤x) (c:0≤z) (k:(b+m)*x≤q+m*z) (s:|r|≤q/2+(t-1)*x):
    (b+t+m/2)*x≤q+g*r+t*x+m*z:=by
  have o:=abs_nonneg g
  have l:0<t:=zero_lt_one.trans_le w
  have p:=lt_min_iff.mp h
  have j:|g| *((b+m)/2+t)<m/2:=(lt_div_iff₀ (by positivity)).mp p.2
  have y:-(g*r)≤|g| *(q/2+(t-1)*x):=
    (neg_le_abs (g*r)).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left s o))
  linarith only [y,mul_le_mul_of_nonneg_right j.le a,
    mul_le_mul_of_nonneg_left k (show 0≤1- |g| /2 by linarith [p.1]),
    mul_nonneg o a,mul_nonneg o (mul_nonneg v.le c)]

end Lowest

end UV.WilsonForm
