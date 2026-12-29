import UV.RelativisticFlightTowerEnd
import UV.RelativisticFlightTowerFeed

/-! The backward-decaying boundary inclusion is paired with the forward exit in the same internal channel. -/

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

variable (f:AllStrength.Sample (ℝ × X)) (v:Lp ℂ 2 μ)

theorem depart_pair :
    ⟪R.inlet μ v,(K.applySpace μ f).vec (M.spaceTime μ)⟫=
      ⟪v,R.depart K μ (f.vec (M.spaceTime μ))⟫ := by
  let A:=K.applySpace μ f
  have e (x:X) :
      (R.slotSample K μ false f).val (M.T,x)=∫ t,(R.band x).exitWeight t*A.val (t,x) ∂M.slab := by
    rw [R.slot_factor,timeStep]
    apply integral_congr_ae
    filter_upwards [M.slab_open_time] with t ht
    rw [directSlot,bareSlot_explicit,if_neg Bool.false_ne_true,if_pos ht.2]
    rfl
  have h:=L2.integrable_inner (𝕜:=ℂ) (R.inlet μ v) (A.vec (M.spaceTime μ))
  have m:Integrable (fun z:ℝ × X=>conj (v z.2)*((R.band z.2).exitWeight z.1*A.val z)) (M.spaceTime μ):=by
    apply h.congr
    filter_upwards [R.inlet_rep μ v,A.rep (M.spaceTime μ)] with z b c
    rw [RCLike.inner_apply,b,c,map_mul,exitWeight,Complex.conj_ofReal]
    ring
  rw [L2.inner_def,L2.inner_def]
  calc
    _=(∫ z:ℝ × X,conj (v z.2)*((R.band z.2).exitWeight z.1*A.val z) ∂M.spaceTime μ) := by
      apply integral_congr_ae
      filter_upwards [R.inlet_rep μ v,A.rep (M.spaceTime μ)] with z b c
      change ⟪R.inlet μ v z,A.vec _ z⟫=_
      rw [RCLike.inner_apply,b,c,map_mul,exitWeight,Complex.conj_ofReal]
      ring
    _=_ := by
      rw [integral_prod_symm _ m]
      apply integral_congr_ae
      filter_upwards [((R.slotSample K μ false f).atX M.T).rep μ] with x hx
      rw [integral_const_mul,RCLike.inner_apply]
      change _=((R.slotSample K μ false f).atX M.T).vec μ x*conj (v x)
      rw [hx,mul_comm _ (conj (v x)),←e]
      rfl

end Rates
end Tower
end Model
end UV.OpticalMoment
