import UV.OpticalEndpointShiftResTerm

/-! Two independent disintegrations of the opened cycle. Site counting and the sum over internal time lists are both untruncated. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping

def atSite (k:Site) (ρ:Measure Tape) : Measure Cycle :=
  (Measure.count (α:=Bool)).prod (M.slab.prod ((Measure.dirac k).prod ρ))

theorem sites_resolved (small:2*|M.g|<M.m) :
    M.cycles=Measure.sum (fun k=>M.atSite k M.strings) := by
  letI:=M.strings_finite small
  unfold cycles atSite
  rw [show (Measure.count:Measure Site)=Measure.sum Measure.dirac from rfl,
    Measure.prod_sum_left,Measure.prod_sum_right,Measure.prod_sum_right]

theorem lengths_resolved (small:2*|M.g|<M.m) (k:Site) :
    M.atSite k M.strings=Measure.sum (fun n=>M.atSite k (M.lengthLaw n)) := by
  letI:=M.length_finite small
  unfold atSite
  rw [show M.strings=Measure.sum M.lengthLaw from rfl,
    Measure.prod_sum_right,Measure.prod_sum_right,Measure.prod_sum_right]

theorem site_trace {k:Site} {ρ:Measure Tape} [IsFiniteMeasure ρ] {f:Cycle→ℂ}
    (i:Integrable f (M.atSite k ρ)) :
    (∫ z,f z ∂M.atSite k ρ) =
      ∑ a:Bool,∫ t,∫ z,f (a,t,k,z) ∂ρ ∂M.slab := by
  rw [atSite] at i ⊢
  rw [integral_prod _ i,←integral_count]
  apply integral_congr_ae
  filter_upwards [i.prod_right_ae] with a h
  rw [integral_prod _ h]
  apply integral_congr_ae
  filter_upwards [h.prod_right_ae] with t b
  rw [integral_prod _ b,integral_dirac]

end Model

end UV.OpticalMoment
