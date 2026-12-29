import UV.OpticalEndpointFormReader

/-! Pair creation tested against finite superpositions is an exact sum. Only modes already present on the bra can contribute. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
namespace Band
variable {I K Γ:Type} [DecidableEq I] [LinearOrder K] [DecidableEq Γ]
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (P:HilbertBasis Γ ℂ (Lp ℂ 2 μ))
variable {p h:I→K} (ip:Function.Injective p) (ih:Function.Injective h)

def entry (p h:I→K) (f:I→I→ℂ) (t:Ω) (x y:Test K Γ) (a:I×I):ℂ:=
  f a.1 a.2*⟪annihilator (h a.2) (annihilator (p a.1) (read P t x)),read P t y⟫
def raise (p h:I→K) (f:I→I→ℂ) (t:Ω) (x y:Test K Γ):ℂ:=
  ∑' a,entry P p h f t x y a

def rows (ip:Function.Injective p) (x:Test K Γ):Finset I:=(active x).preimage p ip.injOn
omit [DecidableEq I] [DecidableEq Γ] in
theorem outside_rows (x:Test K Γ) (f:I→I→ℂ) (t:Ω) (y:Test K Γ) (a:I×I)
    (ha:a∉rows ip x ×ˢ rows ih x):entry P p h f t x y a=0:=by
  simp only [rows,Finset.mem_product,Finset.mem_preimage] at ha
  unfold entry
  by_cases b:p a.1∈active x
  · rw [ann_swap (sample_idle P x (fun k=>ha ⟨b,k⟩) t),inner_zero_left,mul_zero]
  rw [sample_idle P x b t,map_zero,inner_zero_left,mul_zero]

include ip ih
omit [DecidableEq I] [DecidableEq Γ] in
theorem entry_sum (f:I→I→ℂ) (t:Ω) (x y:Test K Γ):
    Summable (entry P p h f t x y):=
  summable_of_ne_finset_zero (outside_rows P ip ih x f t y)
omit [DecidableEq I] [DecidableEq Γ] in
theorem rectangle (f:I→I→ℂ) (t:Ω) (x y:Test K Γ):
    raise P p h f t x y=
      ∑ i∈rows ip x,∑ j∈rows ih x,f i j*⟪annihilator (h j) (annihilator (p i) (read P t x)),read P t y⟫:=by
  rw [raise,tsum_eq_sum (outside_rows P ip ih x f t y),Finset.sum_product]
  rfl

end Band

end UV.WilsonForm
