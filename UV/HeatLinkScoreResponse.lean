import UV.HeatLinkScoreIntegration
import UV.HeatLinkScoreFull

/-! The normalized integration-by-parts identities hold in every finite projection and on the full photon law. The bound on the score of the density does not require a convexity condition. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton.Periodic
open UV.HeatBulk.Variation
variable {a m R : ℝ}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)
  (s : Finset MeanZeroMode) (u : Harmonics.Slots s → ℝ)

include hR
theorem finite_identities :
    ByParts (Volume.tilt hr hR ha e m s) (reading s u) (S hr ha m e s u) (H hr ha m e s u)
      (power u) (weak a hm e) := by
  let P := Volume.tilt hr hR ha e m s
  haveI := P.probability
  refine integrate P (projected hr hR ha hm e s u) ?_ ?_ ?_ (H_bound hr hR ha hm e s u)
  · have y : MemLp (reading s u) 2 (commonGaussian 4) := pair_mem s u
    exact (memLp_congr_ae (P.ac.ae_le y.coeFn_toLp)).mp (P.lp (y.toLp _))
  · exact MemLp.of_bound (measurable_score hr hR ha e s u).aestronglyMeasurable _
      (ae_of_all _ (S_bound hr ha e s u))
  exact (integrable_const _).mono' (measurable_second hr hR ha e s u).aestronglyMeasurable
    (ae_of_all _ (H_bound hr hR ha hm e s u))

theorem full_identities (v : Sample) (hv : Summable fun i => v i^2) :
    ByParts (Volume.density hr hR ha m e) (isonormal normalized_law v)
      (score hr ha m e v) (fieldHess hr ha m e v) (free v) (weak a hm e) :=
  integrate _ (full hr hR ha hm e v hv)
    ((Volume.density hr hR ha m e).lp _) (score_lp hr hR ha e v hv)
    (integrable_hessian hr hR ha hm e v hv)
    (fun x => (maxwell_hessian hr hR ha hm e v hv (realField hr ha x)).2.2)


end UV.HeatBulk.Score
