import UV.HeatBulkGram

/-! Full expansion of the tilted two-point function in real torus modes. Orthogonality uses translation and inversion of the determinant, including the opposite pair. -/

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

def part (F H:Tests) (k:MeanZeroMode) (r:ℝ):=
  Lattice.coeff*(‖momentum B.R k‖^2)⁻¹*
    M.gram B k (amplitude F (momentum B.R k) r) (amplitude H (momentum B.R k) r)

theorem slots_pair:
    ⟪M.A B (wire k (slotsAt B F k)),M.A B (wire k (slotsAt B H k))⟫=
      2*((1/B.R)^4*M.part B F H k (angle k)):=by
  let p:=momentum B.R k
  have s (X:Tests):M.A B (wire k (slotsAt B X k))=
      (Detector.base B.pos k*√2) • M.channel B k (amplitude X p (angle k)):=by
    rw [slotsAt,map_smul,map_smul]
    rfl
  rw [s,s,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,
    mul_pow,Real.sq_sqrt (by norm_num),Detector.base,mul_pow,mass_sq,inv_pow,part,gram]
  unfold p
  ring

theorem signed_covariance:
    HasSum (fun k=>2*((1/B.R)^4*M.part B F H k (angle k))) ⟪M.realField B F,M.realField B H⟫:=by
  have p (X:Tests):HasSum (fun k=>M.A B (wire k (slotsAt B X k))) (M.realField B X):=
    (packed_sum B X).map (M.T B) (M.T B).continuous
  exact (Detector.diagonal (p F) (p H) (fun i j h=>
    Action.orthogonal B.pos B.big M.ha M.hm M.e i j (slotsAt B F i) (slotsAt B H j) h)).congr_fun
      (fun i=>(M.slots_pair B i F H).symm)

end Model
end Volume
end UV.HeatBulk
