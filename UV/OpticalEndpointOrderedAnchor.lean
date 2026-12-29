import UV.OpticalEndpointOrderedTracePrice

/-! Integration at the distinguished hop uses the actual radial occupation, not a supremum of inverse depth on the whole path. -/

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


open SlabOrder SlabKernel
theorem anchor_time (p:M.Path) :
    Integrable (M.anchorRate p) M.slab ∧ (∫ t,M.anchorRate p t ∂M.slab)=M.B p := by
  have eq:M.anchorRate p=ᵐ[M.slab] M.demand p:=by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=M.T))] with t ht
    rw [anchorRate,M.clip_self (Ioc_subset_Icc_self ht)]
  exact ⟨(M.demand_int p).congr eq.symm,(integral_congr_ae eq).trans
    (intervalIntegral.integral_of_le M.ht.le).symm⟩

theorem anchor_full (p:M.Path) (C:ℝ) :
    Integrable (fun x:TwoBandPoint=>C*M.anchorRate p x.1) M.boxLaw ∧
    (∫ x:TwoBandPoint,C*M.anchorRate p x.1 ∂M.boxLaw)=C*M.cellLaw.real univ*M.B p := by
  have h:=((M.anchor_time p).1.const_mul C).comp_fst M.cellLaw
  refine ⟨h,?_⟩
  rw [integral_prod _ h]
  simp only [integral_const,smul_eq_mul,integral_const_mul,(M.anchor_time p).2]
  ring

theorem ordered_abs :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ A:Flux,∀ e:ℝ,∀ n:ℕ,
      (∫ v,‖M.orderedWord p A e n v‖ ∂M.polygonLaw n)≤
        C*M.B p*(M.contraction^2)^n := by
  obtain ⟨c,h,b⟩:=M.edge_cost
  have hr:=M.contraction_nn
  refine ⟨M.contraction*c*M.cellLaw.real univ,by positivity,fun p hp A e n=>?_⟩
  let K:=M.slabHop p A e hp
  have m:=anchored_word (K false) (K true) hr (M.edge_row A e hp _) (M.edge_row A e hp _)
    (M.anchor_full p c).1 (fun x=>mul_nonneg h (M.anchor_nn p x.1))
    (fun _ _=>b p hp A e true _ _) n
  rw [(M.anchor_full p c).2] at m
  refine le_trans (le_of_eq ?_) (m.trans_eq (by ring))
  apply integral_congr_ae
  refine ae_of_all _ fun v=>congrArg norm (Finset.prod_congr rfl fun i _=>?_ )
  simp only [cycleSlot,finRotate_succ_apply]
  split <;> simp_all only [decide_true,decide_false] <;> rfl

end Model

end UV.OpticalMoment
