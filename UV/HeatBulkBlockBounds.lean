import UV.HeatBulkBlockLimits
import UV.HeatBulkRadialPrice

/-! Both comparison symbols and the strict infrared deficit hold simultaneously for all real polarizations, on one set of full measure. -/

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
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
open ConvexLimit
namespace Density
variable {G} (W:G.Density) {p:V} (v w:V)

theorem comparison (h:W.Good p):
    M.low v p≤contract (W.D p) v v ∧ contract (W.D p) v v≤M.high v p:=by
  obtain ⟨k,d,c⟩:=G.following h.1
  have u:=W.mode_limit v v h c
  have s:=avg_limit W.late W.mix ((M.low_ct v h.1).tendsto.comp d)
  have r:=avg_limit W.late W.mix ((M.high_ct v h.1).tendsto.comp d)
  exact ⟨le_of_tendsto_of_tendsto s u (Blend.preserves W.late W.mix
    (Eventually.of_forall fun i=>(M.bracket (t i) v (k i)).1)),
    le_of_tendsto_of_tendsto u r (Blend.preserves W.late W.mix
      (Eventually.of_forall fun i=>(M.bracket (t i) v (k i)).2))⟩

theorem deficit (h:W.Good p) (b:‖p‖<M.r):
    contract (W.D p) v v≤(1-M.c*M.e^2)*‖plane p v‖^2:=by
  obtain ⟨k,d,c⟩:=G.following h.1
  have j:=suppression M.ha M.hm M.e M.reg G.large (fun i=>(t i).big) k d h.1 b
  have l:=avg_limit W.late W.mix ((((plane_ct h.1 v).tendsto.comp d).norm.pow 2).const_mul
    (1-M.c*M.e^2))
  refine le_of_tendsto_of_tendsto (W.mode_limit v v h c) l (Blend.preserves W.late W.mix ?_)
  filter_upwards [j] with i a
  have y:=a _ (plane_orth (momentum (t i).R (k i)) v)
  simp only [Function.comp_apply,plane_mode (t i).pos,gram_self] at y ⊢
  exact y

end Density

end Model.Run
end Volume
end UV.HeatBulk
