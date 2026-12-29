import UV.HeatBulkGramCoordinates

/-! Continuous scalar bounds at all nonzero momenta, with the same depth and weak-charge constant as the finite comparison. -/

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

def modulation (p:V):=M.δ*Real.exp (-M.a*‖p‖)^2
theorem modulation_range (p:V):0≤M.modulation p ∧ M.modulation p≤M.δ:=by
  have h:Real.exp (-M.a*‖p‖)≤1:=exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr M.ha.le) (norm_nonneg _))
  exact ⟨mul_nonneg M.nn (sq_nonneg _),mul_le_of_le_one_right M.nn
    (pow_le_one₀ (exp_pos _).le h)⟩
theorem modulation_small (p:V):M.modulation p<1:=(M.modulation_range p).2.trans_lt M.small
theorem modulation_mode (k:MeanZeroMode):M.modulation (momentum B.R k)=δmode M.a B.R M.hm M.e k:=by
  rw [δmode,screen_read B.pos]
  rfl
def low (v p:V):=‖plane p v‖^2/(1+M.modulation p)
def high (v p:V):=‖plane p v‖^2/(1-M.modulation p)
theorem low_ct {p:V} (z:p≠0):ContinuousAt (M.low v) p:=by
  have b:0<1+M.modulation p:=add_pos_of_pos_of_nonneg one_pos (M.modulation_range p).1
  exact ((plane_ct z v).norm.pow 2).div (by unfold modulation;fun_prop) b.ne'
theorem high_ct {p:V} (z:p≠0):ContinuousAt (M.high v) p:=by
  have b:0<1-M.modulation p:=sub_pos.mpr (M.modulation_small p)
  exact ((plane_ct z v).norm.pow 2).div (by unfold modulation;fun_prop) b.ne'
theorem bracket (k:MeanZeroMode):
    M.low v (momentum B.R k)≤M.gram B k v v ∧ M.gram B k v v≤M.high v (momentum B.R k):=by
  rw [low,high,plane_mode B.pos,M.modulation_mode]
  exact M.gram_bounds B k v

end Model
end Volume
end UV.HeatBulk
