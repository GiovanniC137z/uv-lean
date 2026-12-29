import UV.HeatLinkScoreCovariance
import UV.HeatBulkUniformOperator

/-! The sharp score variance cuts the fourth-order contribution from 24 to 8/7 times the squared curvature coefficient. The bound is uniform in the box and all real tests. -/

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

def improved (a : ℝ) (hm : 0 < m) := loss a hm + 8/7 * coefficient a hm ^ 2

theorem improved_nonneg : 0 ≤ improved a hm :=
  add_nonneg (loss_nn hm) (mul_nonneg (by norm_num) (sq_nonneg _))

theorem smaller : improved a hm < Volume.constant a hm := by
  change loss a hm + 8/7 * coefficient a hm ^ 2 < loss a hm + 24 * coefficient a hm ^ 2
  linarith only [sq_pos_of_pos (coeff_pos (a:=a) hm)]

theorem rate (w : weak a hm e ≤ 1/8) :
    (weak a hm e)^2 / (1-weak a hm e) ≤ 8/7 * coefficient a hm ^ 2 * e^4 := by
  calc _ ≤ (weak a hm e)^2/(7/8) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
       _ = _ := by unfold weak; ring

include hR hu
theorem fourth (w : weak a hm e ≤ 1/8) :
    |observed hr ha m e u - free u - e^2*hess ha m (Variation.read hr ha u)| ≤
      improved a hm * e^4 * free u := by
  rw [exact_split hr hR ha hm e u hu]
  have y := abs_le.mp (expected_hessian hr hR ha hm e u hu w)
  have z := ((score_variance hr hR ha hm e u hu (by linarith)).2).trans
    (mul_le_mul_of_nonneg_right (rate hm e w) (free_nn u))
  have r : 0 ≤ (∫ x,score hr ha m e u x ^ 2 ∂(Volume.density hr hR ha m e).lawMeasure) :=
    integral_nonneg fun _ => sq_nonneg _
  unfold improved
  rw [abs_le]
  constructor <;> linarith only [y.1,y.2,z,r]


end UV.HeatBulk.Score
