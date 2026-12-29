import UV.CriticalWilsonSlice
import UV.CriticalWilsonFieldSum

/-! The angular saving in the covariance of the differentiated chord, directly on the full reciprocal lattice. The σ factor is pulled out before integrating the Gaussian envelope. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.FurtherCurvatureShell
open UV.NextCurvatureLaw UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
local notation "V" => OSFourSpace
variable (D:ChordFrame) {r:ℝ} (hr:0<r) (r1:r≤1)
open UV.RelativeSoft.FlatPhoton

def angleCost := (expCost (D.gap/3))^3 * 2*(1+2/D.gap)
theorem angle_pos :0<angleCost D:=by
  have a:=D.gap_pos
  have:=exp_cost_pos (show 0<D.gap/3 by positivity)
  unfold angleCost
  positivity

include hr r1 in
theorem angle {σ:ℝ} (hs:0<σ) (hσ:σ≤1) (z:V) (F:Finset MeanZeroMode):
    ‖z‖^2*(∑ k∈F,band D r z k) ≤ angleCost D*(σ/r^3)*(1+(‖z‖/σ)^2):=by
  have p:=angle_pos D
  have c:=exp_cost_pos (show 0<D.gap/3 by have:=D.gap_pos;positivity)
  by_cases h:z=0
  · rw [h,norm_zero,zero_pow (by decide:(2:ℕ)≠0),zero_mul]
    positivity
  have a:=D.gap_pos
  have l:=norm_pos_iff.mpr h
  obtain ⟨i,b⟩:=detect D z
  have u:0 < |pull D z i|:=by nlinarith [mul_pos a l]
  have v: ‖z‖^2*(1+|pull D z i|)/|pull D z i| ≤ (1+2/D.gap)*σ*(1+(‖z‖/σ)^2):=by
    have c:‖z‖^2/|pull D z i|≤ 2/D.gap*‖z‖:=by
      field_simp
      linarith only [b]
    have d:‖z‖≤σ*(1+(‖z‖/σ)^2):=by
      field_simp
      nlinarith [sq_nonneg (σ-‖z‖)]
    have v:‖z‖^2≤σ*(1+(‖z‖/σ)^2):=by
      field_simp
      nlinarith [mul_le_of_le_one_right (sq_nonneg ‖z‖) hσ]
    rw [mul_add,mul_one,add_div,mul_div_cancel_right₀ _ u.ne']
    linarith only [v,c,mul_le_mul_of_nonneg_left d (by positivity:0≤2/D.gap)]
  apply (mul_le_mul_of_nonneg_left (sum_band D hr r1 z i (abs_pos.mp u) F) (sq_nonneg _)).trans
  convert mul_le_mul_of_nonneg_left v (by positivity:0≤(expCost (D.gap/3)/r)^3*2) using 1
  · ring
  · unfold angleCost;ring


end UV.CriticalWilson
