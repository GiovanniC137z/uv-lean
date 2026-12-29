import UV.RelativisticFlightTowerEnergy
import UV.RelativisticFlightTowerCost

/-! Schur residual estimate and injectivity with no upper bound on the level or smallness restriction on the hop. -/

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
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

abbrev fwd:=R.fullOp K μ false
abbrev bwd:=R.fullOp K.dagger μ true

theorem off_energy (v:Lp ℂ 2 (M.spaceTime μ)) :
    let h:=R.fwd K μ (R.bwd K μ v)
    M.m*‖h‖^2≤M.chargeCost K μ*‖v-h‖*‖h‖ := by
  intro h
  let ρ:=M.spaceTime μ
  let z:=R.timeRead K.dagger μ true v
  let u:=R.slotSample K μ false z
  let y:=R.timeRead K.dagger μ true (v-h)
  have a:z.vec ρ=R.bwd K μ v:=R.read_vec ..
  have b:u.vec ρ=h:=(R.slot_vec K μ false z).trans (congrArg (R.fwd K μ) a)
  have s:z.vec ρ=y.vec ρ+R.bwd K μ (u.vec ρ):= by
    rw [a,b,show y.vec ρ=R.bwd K μ (v-h) from R.read_vec ..,map_sub,sub_add_cancel]
  have p:M.m*‖h‖^2≤⟪(K.applySpace μ z).vec ρ,u.vec ρ⟫.re := by
    rw [b,show h=R.fwd K μ (z.vec ρ) from congrArg (R.fwd K μ) a.symm]
    exact R.joint_forward K μ z
  refine p.trans ?_
  rw [M.space_duality,s,inner_add_left,Complex.add_re,←M.space_duality,
    ←inner_conj_symm (R.bwd K μ (u.vec ρ)),Complex.conj_re]
  refine (add_le_of_nonpos_right (R.joint_backward K.dagger μ u)).trans ?_
  rw [b]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (R.second_control K μ true (v-h)) (norm_nonneg _)))

theorem off_residual (v:Lp ℂ 2 (M.spaceTime μ)) :
    ‖v‖≤M.costRate K μ*‖v-R.fwd K μ (R.bwd K μ v)‖ := by
  let h:=R.fwd K μ (R.bwd K μ v)
  have e:‖h‖≤M.chargeCost K μ/M.m*‖v-h‖:=by
    rcases (norm_nonneg h).eq_or_lt with z|z
    · rw [←z]
      exact mul_nonneg (div_nonneg (M.chargeCost_nn _ _) M.hm.le) (norm_nonneg _)
    rw [div_mul_eq_mul_div,le_div_iff₀ M.hm,mul_comm]
    apply le_of_mul_le_mul_right _ z
    rw [mul_assoc,←pow_two]
    exact R.off_energy K μ v
  rw [costRate,add_mul,one_mul]
  exact (norm_le_norm_sub_add v h).trans (add_le_add le_rfl e)

theorem off_injective :
    Function.Injective (fun v=>v-R.fwd K μ (R.bwd K μ v)) := by
  intro u v e
  dsimp only at e
  have p:=R.off_residual K μ (u-v)
  rw [map_sub,map_sub,sub_sub_sub_comm,e,sub_self,norm_zero,mul_zero] at p
  exact sub_eq_zero.mp (norm_le_zero_iff.mp p)

end Rates
end Tower
end Model
end UV.OpticalMoment
