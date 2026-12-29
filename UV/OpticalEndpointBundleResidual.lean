import UV.OpticalEndpointBundleUniform

/-! A polynomial bound for the Schur inverse. Pair a forward output with the advanced output of its adjoint block. Only the residual survives with a positive sign. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

abbrev fwd:=M.fullOp K μ false
abbrev bwd:=M.fullOp K.dagger μ true

theorem off_energy (v:Lp ℂ 2 (M.spaceTime μ)) :
    let h:=M.fwd K μ (M.bwd K μ v)
    M.m*‖h‖^2≤M.chargeCost K μ*‖v-h‖*‖h‖ := by
  intro h
  let ρ:=M.spaceTime μ
  let z:=M.timeRead K.dagger μ true v
  let u:=M.slotSample K μ false z
  let y:=M.timeRead K.dagger μ true (v-h)
  have a:z.vec ρ=M.bwd K μ v:=M.read_vec ..
  have b:u.vec ρ=h:=(M.slot_vec K μ false z).trans (congrArg (M.fwd K μ) a)
  have s:z.vec ρ=y.vec ρ+M.bwd K μ (u.vec ρ):= by
    rw [a,b,show y.vec ρ=M.bwd K μ (v-h) from M.read_vec ..,map_sub,sub_add_cancel]
  have p:M.m*‖h‖^2≤⟪(K.applySpace μ z).vec ρ,u.vec ρ⟫.re := by
    rw [b,show h=M.fwd K μ (z.vec ρ) from congrArg (M.fwd K μ) a.symm]
    exact M.joint_forward K μ z
  refine p.trans ?_
  rw [M.space_duality,s,inner_add_left,Complex.add_re,←M.space_duality,
    ←inner_conj_symm (M.bwd K μ (u.vec ρ)),Complex.conj_re]
  refine (add_le_of_nonpos_right (M.joint_backward K.dagger μ u)).trans ?_
  rw [b]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (M.second_control K μ true (v-h)) (norm_nonneg _)))

def costRate := 1+M.chargeCost K μ/M.m

omit [IsFiniteMeasure μ] in
theorem costRate_one : 1≤M.costRate K μ :=
  le_add_of_nonneg_right (div_nonneg (M.chargeCost_nn _ _) M.hm.le)

theorem off_residual (v:Lp ℂ 2 (M.spaceTime μ)) :
    ‖v‖≤M.costRate K μ*‖v-M.fwd K μ (M.bwd K μ v)‖ := by
  let h:=M.fwd K μ (M.bwd K μ v)
  have e:‖h‖≤M.chargeCost K μ/M.m*‖v-h‖:=by
    rcases (norm_nonneg h).eq_or_lt with z|z
    · rw [←z]
      exact mul_nonneg (div_nonneg (M.chargeCost_nn _ _) M.hm.le) (norm_nonneg _)
    rw [div_mul_eq_mul_div,le_div_iff₀ M.hm,mul_comm]
    apply le_of_mul_le_mul_right _ z
    rw [mul_assoc,←pow_two]
    exact M.off_energy K μ v
  rw [costRate,add_mul,one_mul]
  exact (norm_le_norm_sub_add v h).trans (add_le_add le_rfl e)

theorem off_injective :
    Function.Injective (fun v=>v-M.fwd K μ (M.bwd K μ v)) := by
  intro u v e
  dsimp only at e
  have p:=M.off_residual K μ (u-v)
  rw [map_sub,map_sub,sub_sub_sub_comm,e,sub_self,norm_zero,mul_zero] at p
  exact sub_eq_zero.mp (norm_le_zero_iff.mp p)

end Model

end UV.OpticalMoment
