import UV.HeatBulkDensity

/-! A dominated limit for expectations under the actual projected photon laws, including the change in the vacuum denominator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Variation

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.SlabPhoton UV.SlabPhoton.Periodic
open UV.RelativeSoft.Chord UV.BoundedHop
variable {a m R : ℝ} {b : Frame}
open UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell Harmonics Source Volume
variable (hr : 0 < R) (hR : 1 ≤ R) (ha : 0 < a) (hm : 0 < m) (e : ℝ)


open UV.PhotonLimit
include hR
theorem density_limit :
    ∀ᵐ x ∂commonGaussian 4, Tendsto (fun s => (Volume.tilt hr hR ha e m s).f x) atTop
      (𝓝 ((Volume.density hr hR ha m e).f x)) := by
  filter_upwards [projected_limit hr ha hR e m,density_eq (m:=m) hr hR ha e] with x hx hy
  rw [←hy]
  exact hx

theorem mass_limit :
    Tendsto (fun s => (Volume.tilt hr hR ha e m s).mass) atTop
      (𝓝 (Volume.density hr hR ha m e).mass) := by
  exact tendsto_integral_filter_of_dominated_convergence
    (F:=fun s => (Volume.tilt hr hR ha e m s).f) (fun _ => maxWeight ha m (frame hr))
    (Eventually.of_forall fun s => (Volume.tilt hr hR ha e m s).meas.aestronglyMeasurable)
    (Eventually.of_forall fun s => projected_dom hr ha e m s)
    (integrable_const _) (density_limit hr hR ha e)

theorem weighted_limit {f : Finset MeanZeroMode → Sample → ℝ} {g : Sample → ℝ}
    {r : Sample → ℝ} (hi : Integrable r (commonGaussian 4))
    (hj : ∀ s, AEStronglyMeasurable (f s) (commonGaussian 4))
    (hs : ∀ s, ∀ᵐ x ∂commonGaussian 4, ‖f s x‖ ≤ r x)
    (ht : ∀ᵐ x ∂commonGaussian 4, Tendsto (fun s => f s x) atTop (𝓝 (g x))) :
    Tendsto (fun s => ∫ x,f s x ∂(Volume.tilt hr hR ha e m s).lawMeasure) atTop
      (𝓝 (∫ x,g x ∂(Volume.density hr hR ha m e).lawMeasure)) := by
  simp only [Weight.integral]
  apply Tendsto.div _ (mass_limit hr hR ha e) (Volume.density hr hR ha m e).large.ne'
  refine tendsto_integral_filter_of_dominated_convergence (fun x => r x * maxWeight ha m (frame hr))
    (Eventually.of_forall fun s => (hj s).mul
      (Volume.tilt hr hR ha e m s).meas.aestronglyMeasurable) ?_ (hi.mul_const _) ?_
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [hs s,projected_dom hr ha e m s] with x hx hy
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  filter_upwards [ht,density_limit (m:=m) hr hR ha e] with x hx hy
  exact hx.mul hy


end UV.HeatBulk.Variation
