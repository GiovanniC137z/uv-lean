import UV.OpticalEndpointHopTape

/-! The variation measure on all finite unmarked strings. The equality is a Tonelli identity prior to any estimate on the rest of the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping

def weightedTimes (n:ℕ) := (M.visitTimes n).withDensity (fun x=>ENNReal.ofReal (M.costTimes n x))
def strings := Measure.sum fun n=> (M.weightedTimes n).map (encode n)

theorem all_times {f:Tape→ℝ≥0∞} (m:Measurable f) :
    (∫⁻ z,f z ∂M.strings) =
      ∑' n,∫⁻ x,ENNReal.ofReal (M.costTimes n x)*f (encode n x) ∂M.visitTimes n := by
  rw [strings,lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_map m (encode_m n),weightedTimes]
  exact lintegral_withDensity_eq_lintegral_mul _ (M.costTimes_m n).ennreal_ofReal
    (g:=fun x=>f (encode n x)) (m.comp (encode_m n))

theorem strings_finite (h:2*|M.g|<M.m) : IsFiniteMeasure M.strings := by
  constructor
  have a:=M.all_times (f:=fun _=>1) measurable_const
  simp only [lintegral_one,mul_one] at a
  rw [a]
  exact M.times_summable h

end Model

end UV.OpticalMoment
