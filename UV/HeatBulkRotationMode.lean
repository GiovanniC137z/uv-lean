import UV.HeatBulkAction

/-! Opposite signed modes have identical real transverse projections and heat weights. Projection commutes with every paired orthogonal action. -/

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
namespace Action
variable (A:Action)
variable {R a m:ℝ} (hr:0<R) (hR:1≤R) (ha:0<a) (hm:0<m) (e:ℝ)

theorem anti (k:MeanZeroMode):phaseVector (mate k)= -phaseVector k:=by
  ext i
  simp [phaseVector,mate]
theorem momentum_anti (R:ℝ) (k:MeanZeroMode):momentum R (mate k)= -momentum R k:=by
  rw [momentum,momentum,anti,smul_neg]
theorem same_transverse (k:MeanZeroMode):transverse (mate k)=transverse k:=by
  have h:(ℝ ∙ phaseVector (mate k))ᗮ=(ℝ ∙ phaseVector k)ᗮ:=by
    ext v
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right,anti,inner_neg_left,neg_eq_zero]
  unfold transverse
  congr 1
theorem same_amp (k:MeanZeroMode):amp hr a (mate k)=amp hr a k:=by
  have f:latticeFrequency (mate k)=latticeFrequency k:=by
    rw [←frequency_norm,←frequency_norm,anti,norm_neg]
  rw [amp,amp,screen,screen,f]

def signal (X:Sample) (k:MeanZeroMode):V:=WithLp.toLp 2 fun j=>standardized X (k,0,j)
def block (hr:0<R) (a:ℝ) (X:Sample) (k:MeanZeroMode):=
  amp hr a k • transverse k (signal X k)

theorem signal_act (X:Sample) (k:MeanZeroMode):
    signal (A.act X) k=A.c k • signal X k + A.s k • signal X (mate k):=by
  ext j
  change √2*(A.c k*X (k,0,j)+A.s k*X (mate k,0,j))=
    A.c k*(√2*X (k,0,j))+A.s k*(√2*X (mate k,0,j))
  ring
theorem block_act (X:Sample) (k:MeanZeroMode):
    block hr a (A.act X) k=A.c k • block hr a X k + A.s k • block hr a X (mate k):=by
  rw [block,signal_act,map_add,map_smul,map_smul,smul_add,block,block,same_transverse,same_amp]
  rw [smul_comm (amp hr a k),smul_comm (amp hr a k) (A.s k)]

theorem truncated_read (X:Sample) (s:Finset MeanZeroMode) (x:V):
    (truncated hr a s X).A x=∑ k∈s,shape R k x • block hr a X k:=
  Finset.sum_attach s (fun k=>shape R k x • block hr a X k)

end Action
end Volume
end UV.HeatBulk
