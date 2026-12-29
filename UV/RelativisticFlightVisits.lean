import UV.RelativisticFlightBins
import UV.RelativisticFlightMoment

/-! One independent collar draw with law 15a¹⁴ da per event. Motion at common optical height ignores the draw, without altering the flight law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def visits:Measure ℝ:=(volume.restrict (Ioc (0:ℝ) 1)).withDensity
  (fun a=>ENNReal.ofReal (15*a^14))

theorem visit_mass {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f:ℝ→E):
    (∫ a,f a ∂visits)=∫ a:ℝ in Ioc 0 1,(15*a^14) • f a:=by
  rw [visits,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  have h (a:ℝ):0≤15*a^14:=by positivity
  simp_rw [ENNReal.toReal_ofReal (h _)]

instance:IsProbabilityMeasure visits:=by
  have h: (∫ a,(1:ℝ) ∂visits)=1:=by
    rw [visit_mass]
    simp only [smul_eq_mul,mul_one]
    rw [integral_const_mul,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
    norm_num
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact ⟨ENNReal.toReal_eq_one_iff _ |>.mp h⟩

theorem visit_full:∀ᵐ a ∂visits,a∈Ioc (0:ℝ) 1:=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

abbrev slab (T:ℝ):Measure ℝ:=volume.restrict (Ioc 0 T)
abbrev Leap:=ℝ × S
abbrev Event:=Leap × ℝ × ℝ
abbrev Track:=Stream Event
abbrev leaps (m:ℝ):Measure Leap:=(speeds m).prod heat
abbrev intensity (m T:ℝ):Measure Event:=(leaps m).prod ((slab T).prod visits)
abbrev bins (m T:ℝ) (s:ℕ):Measure Event:=((rate m s).prod heat).prod ((slab T).prod visits)
abbrev law (m T:ℝ):Measure Track:=process (bins m T)

theorem all_bins (m T:ℝ):Measure.sum (bins m T)=intensity m T:=by
  unfold intensity leaps
  rw [←rate_sum,Measure.prod_sum_left,Measure.prod_sum_left]

def shift (a:Leap):S:=a.1⁻¹ • a.2
def reflect (p:S):Event→Event:=Prod.map (Prod.map id (flip p)) id
theorem reflect_mp (m T:ℝ) (p:S) (s:ℕ):
    MeasurePreserving (reflect p) (bins m T s) (bins m T s):=
  ((MeasurePreserving.id _).prod (heat_invariant (flip p))).prod (MeasurePreserving.id _)
theorem reflect_zero (p:S):reflect p 0=0:=by
  change ((0,flip p 0),0)=(0:Event)
  rw [map_zero];rfl


end UV.Flight
