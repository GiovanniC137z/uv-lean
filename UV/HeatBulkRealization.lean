import UV.HeatBulkRunField
import UV.PhotonLimitInvariantState

/-! Actual realizations in the continuous dual of the real vector Schwartz space, with a single exceptional null set for all gradient constraints. -/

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
namespace Model
variable (M:Model) (B:Box)
open Fourier Testing Tempered
set_option synthInstance.maxHeartbeats 150000

def smear (i:Fin 4):Tests→L[ℝ] Scalar:=restore.comp (ContinuousLinearMap.proj i)
def gauge:=Tempered.gauge volume smear
def reserve:=Tempered.budget (volume:Measure V) (fun _:Fin 4=>M.price)

structure Realizes (M:Model) (D:Law) (X:Tests→D.H) where
  state:Testing.State D Tests
  reads:state.Reads X
  control:state.Controlled Model.gauge M.reserve
  transverse:∀ᵐ sample ∂D.μ,∀ f,state.z sample (grad f)=0

theorem sensor_int (v:V) (f:Scalar):
    Integrable (fun x=>f x • point B.pos x v):=by
  refine ((f.integrable (μ:=volume)).norm.mul_const (size*‖v‖)).mono'
    (f.continuous.smul (point_cont B.pos B.big v)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_point B.pos B.big ..) (norm_nonneg _)

def realField (F:Tests):=(M.A B) (Fourier.packed B F)
theorem realizable :Nonempty (M.Realizes (M.law B) (M.realField B)):=by
  let Y (i:Fin 4) (x:V):=M.atBox B x (osAxis i).val
  have r (F:Tests):M.realField B F=∑ i,∫ x,smear i F x • Y i x:=by
    rw [realField,Fourier.packed,map_sum]
    refine Finset.sum_congr rfl fun i _=>?_
    have t:=(M.T B).integral_comp_comm (sensor_int B (osAxis i).val (restore (F i)))
    simp only [map_smul] at t
    exact t.symm
  have b (i:Fin 4) (x:V):‖Y i x‖≤M.price:=by
    simpa only [(osAxis i).property,mul_one] using M.at_bound B x (osAxis i).val
  obtain ⟨R,a,h,c⟩:=(M.law B).vector_control volume smear Y
    (fun _=>(M.T B).continuous.comp (point_cont B.pos B.big _))
    (fun _=>M.price) b _ r grad (by intro f;rw [realField,packed_grad,map_zero])
  exact ⟨⟨R,a,h,c⟩⟩

variable {M} {t:ℕ→Box} (G:M.Run t)
theorem Run.realizable :Nonempty (M.Realizes G.P G.field):=by
  obtain ⟨R,a,b,c⟩:=G.P.vector_control volume smear (fun i x=>G.X x (osAxis i).val)
    (fun _=>G.x_ct _) (fun _=>M.price) (fun i x=>by
      simpa only [(osAxis i).property,mul_one] using G.x_norm (osAxis i).val x)
    G.field (fun _=>rfl) grad G.null_grad
  exact ⟨⟨R,a,b,c⟩⟩

end Model
end Volume
end UV.HeatBulk
