import UV.HeatBulkFourierSample

/-! Every Schwartz vector test is periodized by its real Fourier coefficients. Gradients vanish under the orthogonal projection and no constant coefficient is present. -/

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

def amplitude (F:Tests) (p:V) (r:ℝ):V:=∑ i,listen p r (F i) • (osAxis i).val
theorem amp_read (j:Fin 4):amplitude F p r j=listen p r (F j):=by
  rw [←axis_read j (amplitude F p r),amplitude,inner_sum]
  simp only [real_inner_smul_right,axis_read]
  simp [osAxis,EuclideanSpace.single_apply]

theorem grad_amplitude (f:Scalar):
    amplitude (grad f) p r= -listen p (r+π/2) f • p:=by
  ext i
  rw [amp_read,grad,first,PiLp.smul_apply,smul_eq_mul]
  ring

def slotsAt (B:Box) (F:Tests) (k:MeanZeroMode):V:=
  (Detector.base B.pos k*√2) • transverse k (amplitude F (momentum B.R k) (angle k))
def packed (B:Box) (F:Tests):Input:=∑ i,sensor B (restore (F i)) (osAxis i).val

theorem packed_sum:HasSum (fun k=>wire k (slotsAt B F k)) (packed B F):=by
  have t:HasSum (fun k=>∑ i,coefficient B (F i) (osAxis i).val k) (packed B F):=
    hasSum_sum (f:=fun i=>coefficient B (F i) (osAxis i).val)
      (a:=fun i=>sensor B (restore (F i)) (osAxis i).val)
      (fun _ _=>coefficients _ _ _)
  refine t.congr_fun fun i=>?_
  simp only [coefficient,slotsAt,amplitude,map_sum,map_smul,Finset.smul_sum,mul_smul]

theorem trans_slots:⟪momentum B.R k,slotsAt B F k⟫=0:=by
  have t:⟪phaseVector k,transverse k (amplitude F (momentum B.R k) (angle k))⟫=0:=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ _)
  rw [slotsAt,real_inner_smul_right]
  rw [momentum,real_inner_smul_left]
  unfold momentum at t
  rw [t,mul_zero,mul_zero]

theorem packed_grad (f:Scalar):packed B (grad f)=0:=by
  have t:=packed_sum B (grad f)
  simp only [slotsAt,grad_amplitude,map_smul,momentum,transverse,
    Submodule.starProjection_orthogonalComplement_singleton_eq_zero,smul_zero,map_zero] at t
  exact t.unique hasSum_zero

end Fourier
end Volume
end UV.HeatBulk
