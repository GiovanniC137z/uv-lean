import UV.HeatLinkScoreField
import UV.HeatLinkScoreTransfer

/-! Exact Gaussian identities for the full photon law, for every real charge. Only the last variance estimate requires δ < 1. -/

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
  (u : Sample) (hu : Summable fun i => u i ^ 2)

include hR hu

theorem full :
    Moments (Volume.density hr hR ha m e) (isonormal normalized_law u)
      (score hr ha m e u) (fieldHess hr ha m e u) (free u) (weak a hm e) := by
  exact transfer (P:=fun s => Volume.tilt hr hR ha e m s)
    (fun s => projected_dom hr ha e m s) (density_limit hr hR ha e)
    (identify u) (reading_limit u hu)
    (fun s => measurable_score hr hR ha e s (cut s (raw u)))
    (scores_bounded hr ha e u hu) (score_limit hr hR ha e u hu)
    (fun s => measurable_second hr hR ha e s (cut s (raw u)))
    (Eventually.of_forall (hessians_bounded hr hR ha hm e u hu))
    (second_limit_field hr hR ha e u hu)
    (power_limit u hu) (fun s => projected hr hR ha hm e s (cut s (raw u)))

include hm in
theorem exact_split :
    observed hr ha m e u = free u +
      (∫ x,fieldHess hr ha m e u x ∂(Volume.density hr hR ha m e).lawMeasure) +
      ∫ x,score hr ha m e u x ^ 2 ∂(Volume.density hr hR ha m e).lawMeasure := by
  let P := Volume.density hr hR ha m e
  let L := isonormal normalized_law u
  have h := full hr hR ha hm e u hu
  rw [←h.decomposition]
  have q : observed hr ha m e u = variance (commonGaussian 4) P.f L := by
    simp only [observed,variance,P,L,moment_eq]
  have a := h.linear
  rw [UV.PhotonLimit.Weight.integral] at a
  rw [q,variance,test_at_zero,UV.PhotonLimit.Weight.integral]
  simp only [testMoment,pow_one]
  change _ - ((∫ x,L x*P.f x ∂commonGaussian 4)/P.mass)^2 = _
  rw [a,zero_pow (by decide : 2≠0),sub_zero]
  rfl

theorem score_variance (w : weak a hm e < 1) :
    (∫ x,score hr ha m e u x ∂(Volume.density hr hR ha m e).lawMeasure) = 0 ∧
    (∫ x,score hr ha m e u x ^ 2 ∂(Volume.density hr hR ha m e).lawMeasure) ≤
      (weak a hm e)^2 / (1-weak a hm e) * free u :=
  ⟨(full hr hR ha hm e u hu).centered,(full hr hR ha hm e u hu).fluctuation w⟩


end UV.HeatBulk.Score
