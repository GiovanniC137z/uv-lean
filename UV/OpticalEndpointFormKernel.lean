import UV.OpticalEndpointFormYoung
import UV.OpticalEndpointFormLinear

/-! HS control on every rectangle suffices for all finite particle tests, with the same measurable field on both ends of every row. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [LinearOrder K]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))
variable {p h:I→K} (ip:Function.Injective p) (ih:Function.Injective h)

def clamp (r:ℝ):=if r∈interval then r else 1
theorem clamp_mem (r:ℝ):clamp r∈Ioc (0:ℝ) 1:=by
  unfold clamp
  split
  · rename_i h;exact ⟨h.1,h.2.le⟩
  exact ⟨zero_lt_one,le_rfl⟩
theorem clamp_m:Measurable clamp:=Measurable.ite measurableSet_Ioo measurable_id measurable_const

/-- The exponent limit is two for radial Hardy absorption. A uniform positive
angular gap also permits exponents below eight by centrifugal absorption.
Only the pointwise estimate is common to the two arguments. -/
structure Link (Ω I:Type) [MeasurableSpace Ω] (cap:ℝ:=2) where
  val:ℝ→Ω→I→I→ℂ
  m:∀ i j,Measurable (fun z:ℝ×Ω=>val z.1 z.2 i j)
  s:ℝ
  C:ℝ
  pos:0<s
  sub:s<cap
  nn:0≤C
  hs:∀ r t,∀ F G:Finset I,∑ i∈F,∑ j∈G,‖val r t i j‖^2≤C*clamp r^(-s)

namespace Link
variable {cap:ℝ} (L:Link Ω I cap)
def kernel (p h:I→K) (x y:Test K Γ) (r:ℝ) (t:Ω):ℂ:=
  raise P p h (L.val r t) t x y
include ip ih

theorem kernel_m (x y:Test K Γ):
    Measurable (fun z:ℝ×Ω=>L.kernel P p h x y z.1 z.2):=by
  simp only [kernel,rectangle P ip ih]
  refine Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_
  refine (L.m i j).mul ?_
  have a:=((annihilator (p i)).continuous.comp_stronglyMeasurable (sample_m P x))
  have b:=((annihilator (h j)).continuous.comp_stronglyMeasurable a)
  exact (b.inner (𝕜:=ℂ) (sample_m P y)).measurable.comp measurable_snd

theorem kernel_cost (x y:Test K Γ) {m:ℝ} (hm:0<m) (r:ℝ) (t:Ω):
    ‖L.kernel P p h x y r t‖≤m/4*occupation p (rows ip x) (read P t x)+
      1/m*(L.C*clamp r^(-L.s))*‖read P t y‖^2:=
  raise_bound P ip ih _ hm (L.hs r t) t x y
end Link

end Band

end UV.WilsonForm
