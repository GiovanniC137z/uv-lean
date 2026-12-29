import UV.HeatBulkProfileMajorant
import UV.HeatBulkPairing

/-! The integral of the step density equals the exact measured covariance for mixed tests in every finite box, including the empty cell. -/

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

theorem profile_at (p:V):
    M.profile B F H p=combine F H (Lattice.snap B.R p) (M.table B p):=by
  by_cases h:Lattice.key B.R p≠0
  · let i:MeanZeroMode:=⟨_,h⟩
    have s:Lattice.snap B.R p=momentum B.R i:=Lattice.mark_mode B.R i
    have b:M.profile B F H p=M.weightAtMode B F H i:=Lattice.blank_mode (M.weightAtMode B F H) i
    rw [b,s,M.table_at B p h,combine_read,M.contracted,M.contracted,mul_add]
    rfl
  simp [profile,Lattice.lift,Lattice.blank,combine,table,h]

theorem profile_int:Integrable (M.profile B F H):=by
  refine (M.bill_int F H).mono' (Lattice.lift_m ..).aestronglyMeasurable ?_
  exact Lattice.no_zero.mono fun _ z=>M.profile_le B F H z

theorem box_pair:
    (∫ p,M.profile B F H p)=⟪M.realField B F,M.realField B H⟫:=
  (Lattice.accounted B.pos _ (M.profile_int B F H)).unique (M.paired_sum B F H)

end Model
end Volume
end UV.HeatBulk
