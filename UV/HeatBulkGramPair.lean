import UV.HeatBulkGramSum
import UV.HeatBulkReflected

/-! Reindex the same absolutely convergent series by the opposite signed mode. After averaging the real phases the coefficient is exactly the Fourier volume factor (2π)⁻⁴. -/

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
open Fourier
variable (k:MeanZeroMode) (v w:V)
set_option synthInstance.maxHeartbeats 150000
variable (F H:Tests)

def weightAtMode (F H:Tests) (k:MeanZeroMode):=M.part B F H k 0 + M.part B F H k (π/2)

theorem pair_part:
    M.part B F H k (angle k)+M.part B F H (mate k) (angle (mate k))=M.weightAtMode B F H k:=by
  rw [forward_angle,show Fourier.angle k=(if Action.forward k then 0 else π/2) from rfl]
  by_cases h:Action.forward k
  · simp only [h,if_pos,weightAtMode,part,Action.momentum_anti,norm_neg,amp_odd,gram_even]
    simp only [gram,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  simp only [if_neg h,weightAtMode,part,Action.momentum_anti,norm_neg,amp_even,gram_even]
  rw [add_comm]

theorem paired_sum:
    HasSum (fun k=>(1/B.R)^4*M.weightAtMode B F H k) ⟪M.realField B F,M.realField B H⟫:=by
  let E:MeanZeroMode ≃ MeanZeroMode:=⟨mate,mate,Action.twin,Action.twin⟩
  let f:=fun k=>2*((1/B.R)^4*M.part B F H k (angle k))
  have s:HasSum f ⟪M.realField B F,M.realField B H⟫:=M.signed_covariance B F H
  have d:HasSum (fun k=>f (mate k)) ⟪M.realField B F,M.realField B H⟫:=E.hasSum_iff.mpr s
  have w:= (s.add d).mul_left (1/2:ℝ)
  rw [show ∀ x:ℝ,1/2*(x+x)=x by intro x;ring] at w
  refine w.congr_fun fun i=>?_
  rw [←M.pair_part]
  simp only [f]
  ring

end Model
end Volume
end UV.HeatBulk
