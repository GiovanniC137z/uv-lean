import UV.OpticalEndpointFormMean

/-! Add the adjoint pairing after the photon average. The integrals are absolutely convergent on all occupation tests. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K] [DecidableEq Γ]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))
variable {p h:I→K} (ip:Function.Injective p) (ih:Function.Injective h)

namespace Link
variable {cap:ℝ} (L:Link Ω I cap)
def interaction (p h:I→K):Form (Test K Γ):=fun r x y=>
  L.mean P p h r x y+conj (L.mean P p h r y x)

include ip ih

theorem interaction_pair (r:ℝ):Pairing (L.interaction P p h r):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · rw [interaction,interaction,map_add,starRingEnd_self_apply,add_comm]
  · have a:L.kernel P p h (x+y) z r=fun t=>L.kernel P p h x z r t+L.kernel P p h y z r t:=
      funext fun t=>raise_add P ip ih _ t x y z
    have b:L.kernel P p h z (x+y) r=fun t=>L.kernel P p h z x r t+L.kernel P p h z y r t:=
      funext fun t=>raise_later P ip ih _ t x y z
    unfold interaction mean
    rw [a,b,integral_add (L.kernel_int P ip ih x z r) (L.kernel_int P ip ih y z r),
      integral_add (L.kernel_int P ip ih z x r) (L.kernel_int P ip ih z y r),map_add]
    ring
  have a:L.kernel P p h (c • x) y r=fun t=>conj c*L.kernel P p h x y r t:=
    funext fun t=>raise_scale P ip ih _ t x y c
  have b:L.kernel P p h y (c • x) r=fun t=>c*L.kernel P p h y x r t:=
    funext fun t=>raise_next P ip ih _ t x y c
  unfold interaction mean
  rw [a,b,integral_const_mul,integral_const_mul,map_mul,mul_add]

theorem interaction_bound (x y:Test K Γ) {m:ℝ} (hm:0<m) {r:ℝ} (hr:r∈interval):
    ‖L.interaction P p h r x y‖≤m/4*(number x+number y)+
      (1/m*L.C)*r^(-L.s)*(‖embed _ x‖^2+‖embed _ y‖^2):=by
  apply (norm_add_le ..).trans
  rw [Complex.norm_conj]
  apply (add_le_add (L.mean_bound P ip ih x y hm r) (L.mean_bound P ip ih y x hm r)).trans_eq
  rw [clamp,if_pos hr]
  ring

variable [IsFiniteMeasure μ]
omit [DecidableEq Γ] in
theorem interaction_m (x y:Test K Γ):Measurable (fun r=>L.interaction P p h r x y):=by
  have u (a b:Test K Γ):Measurable (fun r=>L.mean P p h r a b):=
    (L.kernel_m P ip ih a b).stronglyMeasurable.integral_prod_right'.measurable
  exact (u x y).add (Complex.continuous_conj.measurable.comp (u y x))
end Link

end Band

end UV.WilsonForm
