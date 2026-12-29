import UV.OpticalEndpointFormKernel
import UV.OpticalEndpointFormObserve

/-! Averaging preserves the row estimate on superpositions with unrestricted photon and matter occupation numbers. -/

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

theorem occupation_int (x:Test K Γ) (p:I→K) (F:Finset I):
    Integrable (fun t=>occupation p F (read P t x)) μ:=
  integrable_finset_sum F (fun i _=>(sample_ann P x (p i)).1)
include ip in
theorem mean_occupation (x:Test K Γ) (F:Finset I):
    (∫ t,occupation p F (read P t x) ∂μ)≤number x:=by
  rw [show (fun t=>occupation p F (read P t x))=
    fun t=>∑ i∈F,‖annihilator (p i) (read P t x)‖^2 from rfl,
    integral_finset_sum F (fun i _=>(sample_ann P x (p i)).1)]
  simp_rw [(sample_ann P x _).2]
  exact ann_injected x F ip

namespace Link
variable {cap:ℝ} (L:Link Ω I cap)

def mean (p h:I→K) (r:ℝ) (x y:Test K Γ):=∫ t,L.kernel P p h x y r t ∂μ

include ip ih
theorem kernel_int (x y:Test K Γ) (r:ℝ):Integrable (L.kernel P p h x y r) μ:=by
  have u:Measurable (L.kernel P p h x y r):=
    (L.kernel_m P ip ih x y).comp (measurable_const.prodMk measurable_id)
  exact (((occupation_int P x p (rows ip x)).const_mul _).add
    ((sample_norm P y).1.const_mul _)).mono' u.aestronglyMeasurable
      (ae_of_all _ (L.kernel_cost P ip ih x y zero_lt_one r))

theorem mean_bound (x y:Test K Γ) {m:ℝ} (hm:0<m) (r:ℝ):
    ‖L.mean P p h r x y‖≤m/4*number x+1/m*(L.C*clamp r^(-L.s))*‖embed _ y‖^2:=by
  have h₁:=occupation_int P x p (rows ip x)
  have h₂:=(sample_norm P y).1
  apply (norm_integral_le_integral_norm ..).trans
  apply (integral_mono (L.kernel_int P ip ih x y r).norm
    ((h₁.const_mul _).add (h₂.const_mul _)) (L.kernel_cost P ip ih x y hm r)).trans
  simp only [Pi.add_apply]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul,
    (sample_norm P y).2]
  exact add_le_add (mul_le_mul_of_nonneg_left (mean_occupation P ip x _) (by positivity)) le_rfl
end Link

end Band

end UV.WilsonForm
