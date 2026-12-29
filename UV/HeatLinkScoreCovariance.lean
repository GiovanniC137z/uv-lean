import UV.HeatLinkScoreDirection

/-! For a transverse boundary test the two variations insert the actual inverse Maxwell multiplier. The determinant alone receives the harmonic readout. -/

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
  {f : Probe} (t : Transverse f)

variable (j : Summable (normPrice R f))

include hr t j in
theorem inverse_direction (k : MeanZeroMode) (l : Fin 4) :
    (∫ x,(Variation.read hr ha (probeSlots R f)).A x l * mode hr k x ∂cellVolume (frame hr)) =
      exp (-a*‖momentum R k‖) * (‖momentum R k‖^2)⁻¹ * f k l := by
  let c := fun i : MeanZeroMode => R/latticeFrequency i
  have y : Summable (value c f) := j.congr fun i => price_norm hr i
  have p : c k/‖momentum R k‖ = (‖momentum R k‖^2)⁻¹ := by
    rw [momentum_norm hr]
    unfold c
    rw [←inv_div (latticeFrequency k) R,div_eq_mul_inv,←sq,inv_pow]
  exact (physical_direction hr ha t c y k l).trans (by rw [p])

include hR j hm in
theorem boundary_covariance :
    let u := probeSlots R f
    let μ := (Volume.density hr hR ha m e).lawMeasure
    (∫ x,score hr ha m e u x ∂μ) = 0 ∧
    susceptibility hr ha m e f = inverseMaxwell R f +
      (∫ x,fieldHess hr ha m e u x ∂μ) + ∫ x,score hr ha m e u x ^ 2 ∂μ := by
  obtain ⟨p,q⟩ := gaussian_price hr j
  have h := exact_split hr hR ha hm e (probeSlots R f) p
  rw [show free (probeSlots R f) = inverseMaxwell R f from q] at h
  exact ⟨(full hr hR ha hm e _ p).centered,h⟩

include t hR j hm in
theorem physical_covariance :
    let u := probeSlots R f
    let μ := (Volume.density hr hR ha m e).lawMeasure
    (∀ k l,(∫ x,(Variation.read hr ha u).A x l * mode hr k x ∂cellVolume (frame hr)) =
      exp (-a*‖momentum R k‖) * (‖momentum R k‖^2)⁻¹ * f k l) ∧
    (∫ x,score hr ha m e u x ∂μ) = 0 ∧
    susceptibility hr ha m e f = inverseMaxwell R f +
      (∫ x,fieldHess hr ha m e u x ∂μ) + ∫ x,score hr ha m e u x ^ 2 ∂μ :=
  ⟨inverse_direction hr ha t j,boundary_covariance hr hR ha hm e j⟩


end UV.HeatBulk.Score
