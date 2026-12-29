import UV.RelativisticFlightTowerVacuum

/-! Taking the logarithm uses strict positivity on compact sets and a uniform tail estimate. No smallness of the hopping strength enters. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
open UV.FixedShell
open UV.Flight
variable {b:ℕ}
namespace Hop
variable (D:Hop)
variable (M:Model)

def freeLog (x:S):=log (D.Z M x)
theorem log_c:Continuous (D.freeLog M):=(D.zcontinuous M).log fun x=>(D.zpos M x).ne'

theorem log_local {u:ℝ} (p:0<u) (h:|u-1|≤1/2):|log u|≤2*|u-1|:=by
  have v:=Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at v
  have k:u⁻¹-1≤2*|u-1|:=by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ p]
    nlinarith [neg_le_abs (u-1),le_abs_self (u-1),abs_nonneg (u-1)]
  exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_sub_one_of_pos p,le_abs_self (u-1),abs_nonneg (u-1)]⟩

theorem log_price:∃ B:ℝ,0≤B ∧ ∀ x,‖D.freeLog M x‖≤B*Grid.shell 4 x:=by
  let c:=D.clearance M
  have h:0≤c:=D.clearance_nn M
  have t:Continuous (fun x=>‖D.freeLog M x‖*(1+‖x‖)^4):=
    (D.log_c M).norm.mul ((continuous_const.add continuous_norm).pow 4)
  obtain ⟨A,k⟩:=(isCompact_closedBall (0:S) (2*c)).bddAbove_image t.continuousOn
  refine ⟨max A (2*c),le_max_of_le_right (by positivity),fun x=>?_⟩
  have w:Grid.shell 4 x=((1+‖x‖)^4)⁻¹:=by rw [Grid.shell,rpow_neg (by positivity),rpow_ofNat]
  by_cases a:x∈Metric.closedBall (0:S) (2*c)
  · rw [w,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact le_max_of_le_left (k (mem_image_of_mem _ a))
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at a
  have d:=D.at_infinity M x
  have r:|D.Z M x-1|≤1/2:=by
    apply d.trans
    rw [w,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    change c*2≤_
    linarith [le_self_pow₀ (show 1≤1+‖x‖ from le_add_of_nonneg_right (norm_nonneg _))
      (by norm_num:4≠0)]
  rw [Real.norm_eq_abs,freeLog]
  apply (log_local (D.zpos M x) r).trans
  apply (mul_le_mul_of_nonneg_left d (by norm_num: (0:ℝ)≤2)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Grid.shell_nn ..)

end Hop
end Tower
end Model
end UV.OpticalMoment
