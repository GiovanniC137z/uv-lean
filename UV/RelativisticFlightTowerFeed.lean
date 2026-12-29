import UV.RelativisticFlightTowerStart

/-! Boundary inclusion with channel-dependent decay. It need not have a bounded left inverse. -/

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
  (R:Rates M X) (K:Entry X) (μ:Measure X)

def inbound (v:Lp ℂ 2 μ) := -R.startSlot μ true M.T v

theorem inbound_rep (v:Lp ℂ 2 μ) :
    ∀ᵐ x ∂M.spaceTime μ,R.inbound μ v x=(R.band x.2).exitWeight x.1*v x.2 := by
  filter_upwards [M.interior_time μ,(R.raw_mem μ true M.T v).coeFn_toLp,
    Lp.coeFn_neg (R.startSlot μ true M.T v)] with x t h e
  rw [inbound,e,Pi.neg_apply,startSlot,h,rawStart,directSlot,bareSlot_explicit,if_pos rfl,
    if_pos t.2,neg_mul,neg_neg,exitWeight]
  change (exp (R.speed x.2*(x.1-M.T)):ℂ)*_=_
  rw [show R.speed x.2*(x.1-M.T)= -R.speed x.2*(M.T-x.1) by ring]
  rfl

def inlet : Lp ℂ 2 μ→L[ℂ]Lp ℂ 2 (M.spaceTime μ) :=
  LinearMap.mkContinuous
    { toFun:=R.inbound μ
      map_add' :=by
        intro v w
        apply Lp.ext
        filter_upwards [R.inbound_rep μ (v+w),R.inbound_rep μ v,R.inbound_rep μ w,
          Lp.coeFn_add (R.inbound μ v) (R.inbound μ w),
          (Measure.quasiMeasurePreserving_snd (μ:=M.slab)).ae (Lp.coeFn_add v w)] with x a b c d e
        change R.inbound μ (v+w) x=(R.inbound μ v+R.inbound μ w) x
        rw [a,e,d,Pi.add_apply,Pi.add_apply,b,c,mul_add]
      map_smul' :=by
        intro c v
        apply Lp.ext
        filter_upwards [R.inbound_rep μ (c • v),R.inbound_rep μ v,Lp.coeFn_smul c (R.inbound μ v),
          (Measure.quasiMeasurePreserving_snd (μ:=M.slab)).ae (Lp.coeFn_smul c v)] with x a b d e
        change R.inbound μ (c • v) x=(c • R.inbound μ v) x
        rw [a,e,d,Pi.smul_apply,Pi.smul_apply,b,mul_smul_comm] }
    (sqrt (M.slab.real univ)) (by
      intro v
      change ‖R.inbound μ v‖≤_
      rw [inbound,norm_neg]
      apply R.start_bound)

theorem inlet_rep (v:Lp ℂ 2 μ) : ∀ᵐ x ∂M.spaceTime μ,R.inlet μ v x=(R.band x.2).exitWeight x.1*v x.2 :=
  R.inbound_rep μ v

end Rates
end Tower
end Model
end UV.OpticalMoment
