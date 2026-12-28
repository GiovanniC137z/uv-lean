import UV.OpticalEndpointGapSeries
import UV.OpticalEndpointGapSample

/-! A single strictly positive, finite normalization after both infinite sums. The sectors are not separately divided or rescaled. -/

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
open Gap

open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

open UV.FixedShell
theorem direct_diagonal (N:ℕ) (v:Gap.Vector) :
    let x:=∫ z,Gap.diagonal (M.sectorVac N) v v z ∂Measure.count.prod M.law
    0≤x.re ∧ x.im=0 ∧ (v≠0 → 0<x.re) := by
  obtain ⟨_,_,b⟩:=direct_bound (M.sector_vac_bound N)
  have h (j:Gap.Sector):=M.sector_diagonal N j (v j)
  obtain ⟨p,q,k⟩:=positive_rows (b v v).1 (fun j=>⟨(h j).1,(h j).2.1⟩)
  refine ⟨p,q,fun hv=>k ?_⟩
  have e:∃ j:Gap.Sector,v j≠0:=by
    by_contra! hz
    apply hv
    apply Subtype.ext;exact funext hz
  obtain ⟨j,l⟩:=e
  exact ⟨j,(h j).2.2 l⟩

def unscaledVacuum (d:Gap.Trace) (N:ℕ) : Term where
  base:=ℕ × Gap.Sector × M.Path
  μ:=Measure.count.prod (Measure.count.prod M.law)
  val:=Gap.prepared (M.sectorVac N) d

theorem trace_finite (d:Gap.Trace) (N:ℕ) : (M.unscaledVacuum d N).good :=
  Gap.trace_bound (M.sector_vac_bound N) d

theorem trace_positive (d:Gap.Trace) (N:ℕ) :
    0<(M.unscaledVacuum d N).value.re ∧ (M.unscaledVacuum d N).value.im=0 := by
  have i:=Gap.trace_bound (M.sector_vac_bound N) d
  have h (k:ℕ):=M.direct_diagonal N (d.col k)
  obtain ⟨_,a,b⟩:=positive_rows i (fun k=>⟨(h k).1,(h k).2.1⟩)
  obtain ⟨k,hk⟩:=d.live
  exact ⟨b ⟨k,(h k).2.2 hk⟩,a⟩

end Model

end UV.OpticalMoment
