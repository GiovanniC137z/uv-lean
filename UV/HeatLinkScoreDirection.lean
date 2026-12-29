import UV.HeatLinkScoreCoordinates

/-! On smooth harmonic readouts the free form is the squared L² gradient norm. The physical Hessian bound retains the squared Poisson factor on every Fourier mode. -/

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

def size (R : ℝ) (k : MeanZeroMode) := ‖momentum R k‖
def source (R : ℝ) := coordinates (size R)
def qform (R : ℝ) (f : Probe) := ∑' k,value (size R) f k
def sampled (a R : ℝ) (f : Probe) :=
  ∑' k, exp (-a * ‖momentum R k‖)^2 * value (size R) f k

variable (j : Summable (value (size R) f))
include j
theorem direction_cost :
    Summable (fun i => source R f i ^ 2) ∧ free (source R f) = qform R f :=
  actual_cost _ j

include t in
theorem active (k : MeanZeroMode) (l : Fin 4) :
    (∫ x,(Variation.read hr ha (source R f)).A x l * mode hr k x ∂cellVolume (frame hr)) =
      exp (-a*‖momentum R k‖) * f k l := by
  have p := (div_pos one_pos hr).trans_le (momentum_gap hr k)
  simpa only [size,div_self p.ne',mul_one] using physical_direction hr ha t (size R) j k l

include hR
theorem classical (F : Connection (frame hr)) :
    let B := Variation.read hr ha (source R f)
    ContDiff ℝ ∞ (potential F B e ha m) ∧
      |second F B e ha m| ≤ weak a hm e * sampled a R f ∧
      |second F B e ha m| ≤ weak a hm e * qform R f := by
  have z := maxwell_hessian hr hR ha hm e _ (direction_cost j).1 F
  rw [(direction_cost j).2] at z
  have eq : filtered a R (source R f) = sampled a R f := filtered_cost hr ha _ j
  rw [eq] at z
  exact z

theorem fluctuations (w : weak a hm e < 1) :
    (∫ x,score hr ha m e (source R f) x ∂(Volume.density hr hR ha m e).lawMeasure) = 0 ∧
    (∫ x,score hr ha m e (source R f) x ^ 2 ∂(Volume.density hr hR ha m e).lawMeasure) ≤
      (weak a hm e)^2 / (1-weak a hm e) * qform R f := by
  rw [←(direction_cost j).2]
  exact score_variance hr hR ha hm e _ (direction_cost j).1 w

theorem expectation (w : weak a hm e ≤ 1/8) :
    |(∫ x,fieldHess hr ha m e (source R f) x ∂(Volume.density hr hR ha m e).lawMeasure) -
      e^2 * hess ha m (Variation.read hr ha (source R f))| ≤
        loss a hm * e^4 * qform R f := by
  rw [←(direction_cost j).2]
  exact expected_hessian hr hR ha hm e _ (direction_cost j).1 w


end UV.HeatBulk.Score
