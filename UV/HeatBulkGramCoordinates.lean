import UV.HeatBulkGram
import UV.HeatBulkProjection

/-! A single real 4 by 4 array represents each projected block, retaining mixed entries. It also represents the zero mode by the zero matrix. -/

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

abbrev SlotPair:=Fin 4×Fin 4
abbrev Table:=SlotPair→ℝ
def contract (D:Table) (v w:V):=∑ i:Fin 4,∑ j:Fin 4,v i*w j*D (i,j)
def entry (k:MeanZeroMode) (j:SlotPair):=M.gram B k (osAxis j.1).val (osAxis j.2).val

theorem resolve (v:V):∑ i:Fin 4,v i • (osAxis i).val=v:=by
  ext i
  rw [←axis_read i (∑ j:Fin 4,v j • (osAxis j).val),inner_sum]
  simp only [real_inner_smul_right,axis_read]
  simp [osAxis,EuclideanSpace.single_apply]

theorem contracted:contract (M.entry B k) v w=M.gram B k v w:=by
  conv => rhs;rw [←resolve v,←resolve w]
  simp only [contract,entry,gram,map_sum,map_smul,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>mul_left_comm ..

def table (p:V) (j:SlotPair):=Lattice.lift B.R (fun k=>M.entry B k j) p

theorem table_at (p:V) (h:Lattice.key B.R p≠0):
    M.table B p=M.entry B ⟨Lattice.key B.R p,h⟩:=by
  funext j
  exact Lattice.blank_mode (fun k=>M.entry B k j) ⟨_,h⟩
theorem table_abs (p:V) (j:SlotPair):|M.table B p j|≤slope M.δ*slope M.δ:=by
  unfold table Lattice.lift Lattice.blank
  split
  next h=>
    simpa only [(osAxis _).property,mul_one,entry] using
      M.gram_abs B ⟨_,h⟩ (osAxis j.1).val (osAxis j.2).val
  simpa using mul_self_nonneg (slope M.δ)

end Model
end Volume
end UV.HeatBulk
