import UV.HeatBulkMagneticSplit

/-! A potential in the third unit direction tests the third magnetic component. Its two spatial derivatives give this transverse momentum vector with no carrier component. -/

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
open Detector PhotonLimit
open scoped Classical
open Fourier Testing
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)

def axis (i:Fin 4):V:=(osAxis i).val
theorem unit (i:Fin 4):‖axis i‖=1:=(osAxis i).property
def blade (k:S):V:=k 1 • axis 1 - k 0 • axis 2
theorem blade_ct:Continuous blade:=by
  exact ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 1).continuous.smul continuous_const).sub
    ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.smul continuous_const)
theorem blade_neg:blade (-k)= -blade k:=by simp [blade,sub_eq_add_neg,add_comm]
theorem blade_first:blade k 1=k 1:=by simp [blade,axis,osAxis,EuclideanSpace.single_apply]
theorem blade_second:blade k 2= -k 0:=by simp [blade,axis,osAxis,EuclideanSpace.single_apply]
theorem blade_time:blade k 0=0:=by simp [blade,axis,osAxis,EuclideanSpace.single_apply]
theorem blade_transverse:⟪join q k,blade k⟫=0:=by
  rw [blade,real_inner_comm,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    axis,axis,axis_read,axis_read,show (1:Fin 4)=(0:Fin 3).succ from rfl,
    show (2:Fin 4)=(1:Fin 3).succ from rfl,spatial,spatial]
  ring

def curl (f:Scalar):Tests:=![0,Fourier.d 2 f,-Fourier.d 1 f,0]
theorem curl_read (f:Scalar) (x:V):curl f 1 x=fderiv ℝ f x (axis 2) ∧
    curl f 2 x= -fderiv ℝ f x (axis 1):=⟨rfl,rfl⟩

end Magnetic
end Volume
end UV.HeatBulk
