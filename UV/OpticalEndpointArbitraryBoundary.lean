import UV.OpticalEndpointArbitraryPairing

/-! Operator identity on the physical time slab. The jump diagonal disappears only after integration against Lebesgue time. -/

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



open SlabKernel

def forwardLeg : Bounded ℝ where
  val:=M.directSlot false
  measurable:=M.timeSlots.bareSlot_m false measurable_fst measurable_snd
  bound:=1
  nonneg:=zero_le_one
  bounded:=M.slot_one false

theorem exit_mem : MemLp M.exitWeight 2 M.slab := by
  refine MemLp.of_bound (by unfold exitWeight;fun_prop) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [exitWeight,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr M.hm.le)
    (sub_nonneg.mpr hs.2))

def terminal := M.exit_mem.toLp _
abbrev timeH := Lp ℂ 2 M.slab
abbrev Pleg := operator M.slab M.forwardLeg
abbrev Qleg := operator M.slab (transposeConj M.forwardLeg)

theorem exit_pair (f:M.timeH) :
    ⟪M.terminal,f⟫=∫ s,M.exitWeight s*f s ∂M.slab := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [M.exit_mem.coeFn_toLp] with s hs
  rw [RCLike.inner_apply,terminal,hs,exitWeight,Complex.conj_ofReal,mul_comm]

theorem time_row_int (K:Bounded ℝ) (f:M.timeH) (t:ℝ) :
    Integrable (fun s=>K.val t s*f s) M.slab := by
  apply (((Lp.memLp f).integrable (by norm_num)).norm.const_mul K.bound).mono'
  · exact ((K.measurable.comp (measurable_const.prodMk measurable_id)).mul
      (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable
  · refine ae_of_all _ fun s=>?_
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (K.bounded t s) (norm_nonneg _))

theorem boundary_identity (f:M.timeH) :
    (2*M.m:ℂ) • M.Qleg (M.Pleg f)+⟪M.terminal,f⟫ • M.terminal=M.Qleg f+M.Pleg f := by
  let K:=M.forwardLeg
  let L:=transposeConj K
  let R:=sew M.slab L K
  have c:M.Qleg (M.Pleg f)=operator M.slab R f:=by rw [show R=sew M.slab L K from rfl,sew_operator];rfl
  rw [c]
  apply Lp.ext
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    Lp.coeFn_add ((2*M.m:ℂ) • operator M.slab R f) (⟪M.terminal,f⟫ • M.terminal),
    Lp.coeFn_add (M.Qleg f) (M.Pleg f),Lp.coeFn_smul (2*M.m:ℂ) (operator M.slab R f),
    Lp.coeFn_smul ⟪M.terminal,f⟫ M.terminal,M.exit_mem.coeFn_toLp,
    operator_coe M.slab R f,operator_coe M.slab L f,operator_coe M.slab K f] with t ht a b u v w r l k
  simp only [a,b,Pi.add_apply,u,v,Pi.smul_apply,smul_eq_mul,r,Qleg,Pleg]
  change _+_ * M.terminal t=operator M.slab L f t+operator M.slab K f t
  rw [l,k,terminal,w,←integral_add (M.time_row_int L f t) (M.time_row_int K f t)]
  have i:Integrable (fun s=>M.exitWeight s*f s) M.slab:=by
    apply (L2.integrable_inner (𝕜:=ℂ) M.terminal f).congr
    filter_upwards [M.exit_mem.coeFn_toLp] with s hs
    rw [RCLike.inner_apply,terminal,hs,exitWeight,Complex.conj_ofReal,mul_comm]
  rw [show M.exit_mem.toLp _=M.terminal from rfl,M.exit_pair,
      ←integral_const_mul,←integral_mul_const,
      ←integral_add ((M.time_row_int R f t).const_mul _) (i.mul_const _)]
  apply integral_congr_ae
  have hne : ∀ᵐ s ∂M.slab,s≠t := by
    simp only [ae_iff,ne_eq,not_not]
    exact measure_singleton t
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hne] with s hs hn
  simp only [L,K,R,sew,transposeConj,forwardLeg,slot_real]
  linear_combination f s * (M.slot_pair ht hs hn.symm)

end Model

end UV.OpticalMoment
