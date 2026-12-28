import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboRestrict

/-! The centered susceptibility for every square summable probe is sandwiched by its free value. The lower side has no weak-charge restriction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a m : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (hm : 0<m) (e : ℝ)

def observed (hr : 0<R) (ha : 0<a) (m e : ℝ) (u : Sample) :=
  variance (commonGaussian 4) (exactWeight hr ha e m) (isonormal normalized_law u)

include hR
theorem cylinder_inequality (u : Sample) (t : Finset (ModeSlot 4)) :
    Between (coefficient a hm*e^2) (cost t u)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => cylinder t u (standardized X))) := by
  apply cut_test normalized_law (projected_meas hr hR ha e m) (projected_dom hr ha e m)
    (zero_lt_one.trans_le (normalization hr hR ha e m)).ne' (projected_limit hr ha hR e m) t u
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  have h := cutoff_susceptibility hr hR ha hm e s (restrictedTest s t u)
  simp_rw [restrict_power hs u,restrict_pairing hs u] at h
  exact h

theorem comparison (u : Sample) (hu : Summable (fun i => u i^2)) :
    Between (coefficient a hm*e^2) (∑' i,u i^2) (observed hr ha m e u) :=
  comparison_closure normalized_law (actual_meas hr hR ha e m) (exact_dom hr ha e m) hu
    (cylinder_inequality hr hR ha hm e u)

end UV.SlabPhoton.Harmonics
