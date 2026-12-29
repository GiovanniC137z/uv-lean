import UV.HeatBulkFourierVector
import UV.PhotonLimitTranslate

/-! The sign of the sine slot is fixed by the original real-torus mode. Translating tests implements the adjoint rotation on this same pair of slots. -/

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
open Detector Model.Run
variable (B:Box) (F:Tests) (k:MeanZeroMode) (p:V) (r:ℝ)
set_option synthInstance.maxHeartbeats 145000
variable (f:Scalar)

open PhotonLimit.Tempered
def shiftTests (h:V):Tests→L[ℝ] Tests:=ContinuousLinearMap.pi fun i=>
  (shift h).comp (ContinuousLinearMap.proj i)
variable (h x:V)

theorem tone_shift (R:ℝ):
    tone (momentum R k) (angle k) (h+x)=
    cos (turn R h k)*tone (momentum R k) (angle k) x +
    -sin (turn R h k)*tone (momentum R (mate k)) (angle (mate k)) x:=by
  have a:=sideband R k x h
  simp only [shape_eq,horizontal,vertical,add_comm x h] at a
  apply mul_left_cancel₀ (show √(2:ℝ)≠0 by positivity)
  linarith only [a]

theorem listen_shift (R:ℝ):
    listen (momentum R k) (angle k) (shift h f)=
    cos (turn R h k)*listen (momentum R k) (angle k) f +
    -sin (turn R h k)*listen (momentum R (mate k)) (angle (mate k)) f:=by
  unfold listen
  rw [←integral_add_left_eq_self _ h]
  simp only [shift_read,tone_shift,add_mul,mul_assoc]
  rw [integral_add ((tone_int _ _ f).const_mul _) ((tone_int _ _ f).const_mul _),
     integral_const_mul,integral_const_mul]

theorem amp_shift (R:ℝ):
    amplitude (shiftTests h F) (momentum R k) (angle k)=
    cos (turn R h k) • amplitude F (momentum R k) (angle k) +
    -sin (turn R h k) • amplitude F (momentum R (mate k)) (angle (mate k)):=by
  ext i
  simp only [amp_read,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact listen_shift k (F i) h R

theorem slot_shift:
    slotsAt B (shiftTests h F) k=cos (turn B.R h k) • slotsAt B F k+
      -sin (turn B.R h k) • slotsAt B F (mate k):=by
  simp only [slotsAt,amp_shift,map_add,map_smul,Detector.base,Action.momentum_anti,
    Action.same_transverse,norm_neg,smul_add,smul_smul]
  rw [mul_comm _ (cos _),mul_comm _ (-sin _)]

end Fourier
end Volume
end UV.HeatBulk
