import UV.HeatBulkGramPair
import UV.HeatBulkAmplitudeBound

/-! A single integrable majorant for any pair of Schwartz probes, valid in every box. The origin cell contributes exactly zero. -/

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

def expense (F H:Tests):=8*Lattice.coeff*(slope M.δ*fee F)*(slope M.δ*fee H)
theorem expense_nn:0≤M.expense F H:=by
  have a:=fee_nn F
  have b:=fee_nn H
  have c:=slope_pos M.small
  have d:=Lattice.coeff_pos
  unfold expense
  positivity

theorem part_le (r:ℝ):|M.part B F H k r|≤M.expense F H*Lattice.guard (momentum B.R k):=by
  let p:=momentum B.R k
  have a:=fee_nn F
  have b:=fee_nn H
  have c:=slope_pos M.small
  have d:=Lattice.coeff_pos
  have e:=Lattice.smooth_pos p
  have l:=M.gram_abs B k (amplitude F p r) (amplitude H p r)
  have y:=l.trans (mul_le_mul (mul_le_mul_of_nonneg_left (amp_le F p r) c.le)
    (mul_le_mul_of_nonneg_left (amp_le H p r) c.le) (by positivity) (by positivity))
  rw [part,abs_mul,abs_of_nonneg (by positivity:0≤Lattice.coeff*(‖momentum B.R k‖^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left y (by positivity)).trans ?_
  have s:=mul_le_mul_of_nonneg_left (Lattice.smooth_guard p)
    (by positivity:0≤Lattice.coeff*(slope M.δ*fee F)*(slope M.δ*fee H))
  unfold p at *
  rw [inv_pow] at s
  unfold expense
  linarith only [s]
def bill (F H:Tests) (p:V):=(M.expense F H+M.expense F H)*(390625*Lattice.guard p)
theorem bill_int:Integrable (M.bill F H):=(Lattice.guard_int.const_mul _).const_mul _
def profile (F H:Tests):=Lattice.lift B.R (M.weightAtMode B F H)
theorem profile_le {p:V} (z:p≠0):|M.profile B F H p|≤M.bill F H p:=by
  have a:=M.expense_nn F H
  unfold profile Lattice.lift Lattice.blank
  split
  next h=>
    let i:MeanZeroMode:=⟨Lattice.key B.R p,h⟩
    refine (abs_add_le ..).trans ((add_le_add (M.part_le B i F H 0)
      (M.part_le B i F H (π/2))).trans ?_)
    rw [←add_mul,←Lattice.mark_mode]
    exact mul_le_mul_of_nonneg_left (Lattice.guarded B.big z) (add_nonneg a a)
  rw [abs_zero,bill]
  have :=Lattice.guard_pos p
  positivity

end Model
end Volume
end UV.HeatBulk
