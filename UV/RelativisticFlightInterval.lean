import UV.RelativisticFlightTogether

/-! Measurable increment on an arbitrary carrier interval. The outside lengths permit external endpoints arbitrarily far beyond the measured slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

theorem travel_joint {Y:Type} [MeasurableSpace Y] {w:Y→Track} {s u:Y→ℝ}
    (a:Measurable w) (b:Measurable s) (c:Measurable u):
    Measurable (fun y=>travel (Ioc (s y) (u y)) (w y)):=by
  refine packet_joint (v:=fun y=>inside (Ioc (s y) (u y))) a (fun j=>?_)
  simp only [inside,Set.indicator,mem_Ioc]
  exact Measurable.ite ((measurableSet_lt b ((time_m j).comp a)).inter
    (measurableSet_le ((time_m j).comp a) c)) ((jump_m j).comp a) measurable_const

def leading (s u:ℝ):=min (max s u) 0-min (min s u) 0
def trailing (T s u:ℝ):=max (max s u) T-max (min s u) T

theorem leading_nn (s u:ℝ):0≤leading s u:=sub_nonneg.mpr (min_le_min_right 0 (min_le_max ..))
theorem trailing_nn (T s u:ℝ):0≤trailing T s u:=sub_nonneg.mpr (max_le_max_right T (min_le_max ..))

def momentumAt (rev:Bool) (x:S):=if rev then -x else x
theorem momentum_norm (rev:Bool) (x:S):‖momentumAt rev x‖=‖x‖:=by
  cases rev <;> simp [momentumAt]
theorem momentumAt_m {Y:Type} [MeasurableSpace Y] {v:Y→S} (rev:Bool) (a:Measurable v):
    Measurable (fun y=>momentumAt rev (v y)):=by cases rev;exact a;exact a.neg


end UV.Flight
