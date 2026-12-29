import UV.OpticalEndpointBundleInward

/-! The free boundary injection has a bounded left inverse. This step uses the actual positive slab length. -/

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
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]

theorem slab_volume : M.slab.real univ=M.T := by
  rw [measureReal_def,slab,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_ofReal M.ht.le]

theorem exit_mass : (⟪M.terminal,M.terminal⟫:ℂ)≠0 := by
  suffices M.terminal≠0 by exact inner_self_ne_zero.mpr this
  have h:M.slab≠0 := by
    intro h
    have a:=M.slab_volume
    rw [h,measureReal_def,Measure.coe_zero,Pi.zero_apply,ENNReal.toReal_zero] at a
    exact M.ht.ne a
  letI : NeZero M.slab:=⟨h⟩
  intro e
  have p:=M.exit_mem.coeFn_toLp
  rw [show M.exit_mem.toLp _=M.terminal from rfl,e] at p
  obtain ⟨s,hs,hz⟩:=(p.and (Lp.coeFn_zero ℂ 2 M.slab)).exists
  exact (Complex.ofReal_ne_zero.mpr (exp_pos _).ne') (hs.symm.trans hz)

theorem inlet_pair (v w:Lp ℂ 2 μ) :
    ⟪M.inlet μ v,M.inlet μ w⟫=⟪M.terminal,M.terminal⟫*⟪v,w⟫ := by
  simp only [L2.inner_def]
  rw [←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [M.inlet_rep μ v,M.inlet_rep μ w,
    (Measure.quasiMeasurePreserving_fst (ν:=μ)).ae M.exit_mem.coeFn_toLp] with x a b d
  simp only [terminal,a,b,d,RCLike.inner_apply,map_mul]
  ring

def retract := (⟪M.terminal,M.terminal⟫:ℂ)⁻¹ • (M.inlet μ).adjoint

theorem retract_inlet (x:Lp ℂ 2 μ) : M.retract μ (M.inlet μ x)=x := by
  apply ext_inner_left ℂ
  intro y
  rw [retract,ContinuousLinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.adjoint_inner_right,
    M.inlet_pair,inv_mul_cancel_left₀ M.exit_mass]

end Model

end UV.OpticalMoment
