import UV.HeatBulkRunBeam
import UV.HeatBulkFourierCancel

/-! Exact periodization. The detector's auxiliary multiplier disappears, leaving the original signed Fourier coefficient and the unsampled Maxwell denominator. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open scoped Classical
namespace Fourier
variable (p:V) (r:ℝ) (f:Scalar)
open Detector Model.Run
variable (B:Box) (v:V) (k:MeanZeroMode)
set_option synthInstance.maxHeartbeats 145000

def angle (k:MeanZeroMode):ℝ:=if 0<k.val (firstActive k) then 0 else π/2
theorem shape_eq (R:ℝ) (x:V):shape R k x=√2*tone (momentum R k) (angle k) x:=by
  rw [tone,←Action.turn_inner,angle,shape_read,turn]
  split <;> simp [Real.cos_add_pi_div_two]

def coefficient (B:Box) (f:Scalar) (v:V) (k:MeanZeroMode):Input:=
  wire k ((Detector.base B.pos k*√2*listen (momentum B.R k) (angle k) f) • transverse k v)

theorem reweight:
    (∫ x,restore f x • wire k (packet B.pos x v k))=coefficient B f v k:=by
  let p:=momentum B.R k
  have e (x:V):restore f x • wire k (packet B.pos x v k)=
      (Detector.factor B.pos k*√2*(tone p (angle k) x*restore f x)) • wire k (transverse k v):=by
    rw [packet,shape_eq,map_smul,smul_smul]
    unfold p
    congr 1
    ring
  simp_rw [e,integral_smul_const,integral_const_mul]
  change (Detector.factor B.pos k*√2*listen p (angle k) (restore f)) • _=_
  rw [coefficient,map_smul,Detector.factor,mul_right_comm _ (Lattice.smooth _),
    mul_assoc (Detector.base B.pos k*√2),cancel]

theorem coefficients:HasSum (coefficient B f v) (sensor B (restore f) v):=by
  let g:=fun k x=>restore f x • wire k (packet B.pos x v k)
  have b:Summable (fun k=>wall B.pos k*‖v‖):=(sum_wall B.pos B.big).mul_right _
  have e:coefficient B f v=fun k=>∫ x,g k x:=funext fun k=>(reweight f B v k).symm
  rw [e,sensor]
  apply hasSum_integral_of_dominated_convergence (F:=g) (fun k x=>‖restore f x‖*(wall B.pos k*‖v‖))
  · intro i
    have c:Continuous (wire i):=(wire i).continuous_of_finiteDimensional
    exact ((restore f).continuous.smul (c.comp
      ((continuous_const.mul (shape_cont B.R i)).smul continuous_const))).aestronglyMeasurable
  · intro i
    filter_upwards with x
    rw [show g i x=restore f x • wire i (packet B.pos x v i) from rfl,norm_smul,wire_norm]
    exact mul_le_mul_of_nonneg_left (packet_le B.pos i x v) (norm_nonneg _)
  · exact ae_of_all _ fun x=>b.mul_left ‖restore f x‖
  · simp_rw [tsum_mul_left]
    exact (restore f).integrable.norm.mul_const _
  exact ae_of_all _ fun x=>(point_sum B.pos B.big x v).const_smul _

end Fourier
end Volume
end UV.HeatBulk
