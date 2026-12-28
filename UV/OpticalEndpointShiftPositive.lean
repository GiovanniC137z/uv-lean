import UV.OpticalEndpointShiftVacuum

/-! Sum the diagonal only after reflection. No positivity is imposed on the determinant at an individual history. -/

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


open UV.FixedShell
open Gap
variable (hb:M.E.b=0) (D:BundleGap)
theorem wind_diagonal (v:D.Vector) :
    let x:=∫ z,D.diagonal (Equiv.refl _) (M.windVac hb D) v v z ∂Measure.count.prod M.geometry
    0≤x.re ∧ x.im=0 ∧ (v≠0 → 0<x.re) := by
  obtain ⟨_,_,b⟩:=D.direct_bound (Equiv.refl _) (M.windVac_bound hb D)
  have h (j:D.Sector):=M.windVac_positive hb D j (v j)
  obtain ⟨p,q,k⟩:=positive_rows (b v v).1 (fun j=>⟨(h j).1,(h j).2.1⟩)
  refine ⟨p,q,fun hv=>k ?_⟩
  have e:∃ j:D.Sector,v j≠0:=by
    by_contra! hz
    apply hv
    apply Subtype.ext;exact funext hz
  obtain ⟨j,l⟩:=e
  exact ⟨j,(h j).2.2 l⟩

def gappedVacuum (d:D.Trace) : Term where
  base:=ℕ × D.Sector × M.History
  μ:=Measure.count.prod (Measure.count.prod M.geometry)
  val:=D.prepared (Equiv.refl _) (M.windVac hb D) d

theorem wind_finite (d:D.Trace) : (M.gappedVacuum hb D d).good :=
  D.trace_bound (Equiv.refl _) (M.windVac_bound hb D) d

theorem wind_positive (d:D.Trace) :
    0<(M.gappedVacuum hb D d).value.re ∧ (M.gappedVacuum hb D d).value.im=0 := by
  have i:=D.trace_bound (Equiv.refl _) (M.windVac_bound hb D) d
  have h (k:ℕ):=M.wind_diagonal hb D (d.col k)
  obtain ⟨_,a,b⟩:=positive_rows i (fun k=>⟨(h k).1,(h k).2.1⟩)
  obtain ⟨k,hk⟩:=d.live
  exact ⟨b ⟨k,(h k).2.2 hk⟩,a⟩

end Model

end UV.OpticalMoment
