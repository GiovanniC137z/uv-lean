import UV.OpticalEndpointFormEntry

/-! Linearity of the created pair form before taking any row estimate. -/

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

include ip ih
variable (f:I→I→ℂ) (t:Ω) (x y z:Test K Γ)
theorem raise_add (z:Test K Γ):
    raise P p h f t (x+y) z=raise P p h f t x z+raise P p h f t y z:=by
  rw [raise,raise,raise,←(entry_sum P ip ih f t x z).tsum_add (entry_sum P ip ih f t y z)]
  exact tsum_congr fun a=>by simp only [entry,map_add,inner_add_left,mul_add]
theorem raise_later (z:Test K Γ):
    raise P p h f t z (x+y)=raise P p h f t z x+raise P p h f t z y:=by
  rw [raise,raise,raise,←(entry_sum P ip ih f t z x).tsum_add (entry_sum P ip ih f t z y)]
  exact tsum_congr fun a=>by simp only [entry,map_add,inner_add_right,mul_add]
theorem raise_scale (c:ℂ):
    raise P p h f t (c • x) y=conj c*raise P p h f t x y:=by
  rw [raise,raise,←(entry_sum P ip ih f t x y).tsum_mul_left]
  exact tsum_congr fun a=>by simp only [entry,map_smul,inner_smul_left,mul_left_comm (conj c)]
theorem raise_next (c:ℂ):
    raise P p h f t y (c • x)=c*raise P p h f t y x:=by
  rw [raise,raise,←(entry_sum P ip ih f t y x).tsum_mul_left]
  exact tsum_congr fun a=>by simp only [entry,map_smul,inner_smul_right,mul_left_comm c]

end Band

end UV.WilsonForm
