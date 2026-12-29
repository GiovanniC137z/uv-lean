import UV.OpticalEndpointBundleIncoming
import UV.OpticalEndpointBundleAssembly

/-! Boundary injection at the inward endpoint of a slab. The free factor has the positive exponential sign convention for a reversed time coordinate. -/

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

theorem slab_open_time : ∀ᵐ t ∂M.slab,t ∈ Ioo 0 M.T := by
  rw [slab,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

omit [IsFiniteMeasure μ] in
theorem interior_time : ∀ᵐ x ∂M.spaceTime μ,x.1∈Ioo 0 M.T :=
  Measure.quasiMeasurePreserving_fst.ae M.slab_open_time

def inbound (v:Lp ℂ 2 μ) := -M.startSlot μ true M.T v

theorem inbound_rep (v:Lp ℂ 2 μ) :
    ∀ᵐ x ∂M.spaceTime μ,M.inbound μ v x=M.exitWeight x.1*v x.2 := by
  filter_upwards [M.interior_time μ,(M.raw_mem μ true M.T v).coeFn_toLp,
    Lp.coeFn_neg (M.startSlot μ true M.T v)] with x t h e
  rw [inbound,e,Pi.neg_apply,startSlot,h,rawStart,directSlot,bareSlot_explicit,if_pos rfl,
    if_pos t.2,neg_mul,neg_neg,exitWeight]
  change (exp (M.m*(x.1-M.T)):ℂ)*_=_
  rw [show M.m*(x.1-M.T)= -M.m*(M.T-x.1) by ring]

def inlet : Lp ℂ 2 μ→L[ℂ]Lp ℂ 2 (M.spaceTime μ) :=
  LinearMap.mkContinuous
    { toFun:=M.inbound μ
      map_add' :=by
        intro v w
        apply Lp.ext
        filter_upwards [M.inbound_rep μ (v+w),M.inbound_rep μ v,M.inbound_rep μ w,
          Lp.coeFn_add (M.inbound μ v) (M.inbound μ w),
          (Measure.quasiMeasurePreserving_snd (μ:=M.slab)).ae (Lp.coeFn_add v w)] with x a b c d e
        change M.inbound μ (v+w) x=(M.inbound μ v+M.inbound μ w) x
        rw [a,e,d,Pi.add_apply,Pi.add_apply,b,c,mul_add]
      map_smul' :=by
        intro c v
        apply Lp.ext
        filter_upwards [M.inbound_rep μ (c • v),M.inbound_rep μ v,Lp.coeFn_smul c (M.inbound μ v),
          (Measure.quasiMeasurePreserving_snd (μ:=M.slab)).ae (Lp.coeFn_smul c v)] with x a b d e
        change M.inbound μ (c • v) x=(c • M.inbound μ v) x
        rw [a,e,d,Pi.smul_apply,Pi.smul_apply,b,mul_smul_comm] }
    (sqrt (M.slab.real univ)) (by
      intro v
      change ‖M.inbound μ v‖≤_
      rw [inbound,norm_neg]
      apply M.start_bound)

theorem inlet_rep (v:Lp ℂ 2 μ) : ∀ᵐ x ∂M.spaceTime μ,M.inlet μ v x=M.exitWeight x.1*v x.2 :=
  M.inbound_rep μ v

end Model

end UV.OpticalMoment
