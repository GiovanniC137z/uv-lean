import UV.OpticalEndpointBundleReturn

/-! The terminal row is the pairing with the inbound exponential after spatial action. Point evaluations are made on the specified bounded representative. -/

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
variable (K L R:Entry X)

variable (f:AllStrength.Sample (ℝ × X)) (v:Lp ℂ 2 μ)

theorem depart_pair :
    ⟪M.inlet μ v,(K.applySpace μ f).vec (M.spaceTime μ)⟫=
      ⟪v,M.depart μ K (f.vec (M.spaceTime μ))⟫ := by
  let A:=K.applySpace μ f
  have e (x:X) :
      (M.slotSample K μ false f).val (M.T,x)=∫ t,M.exitWeight t*A.val (t,x) ∂M.slab := by
    rw [M.slot_factor,timeStep]
    apply integral_congr_ae
    filter_upwards [M.slab_open_time] with t ht
    rw [directSlot,bareSlot_explicit,if_neg Bool.false_ne_true,if_pos ht.2]
    rfl
  have h:=L2.integrable_inner (𝕜:=ℂ) (M.inlet μ v) (A.vec (M.spaceTime μ))
  have m:Integrable (fun z:ℝ × X=>conj (v z.2)*(M.exitWeight z.1*A.val z)) (M.spaceTime μ):=by
    apply h.congr
    filter_upwards [M.inlet_rep μ v,A.rep (M.spaceTime μ)] with z b c
    rw [RCLike.inner_apply,b,c,map_mul,exitWeight,Complex.conj_ofReal]
    ring
  rw [L2.inner_def,L2.inner_def]
  calc
    _=(∫ z:ℝ × X,conj (v z.2)*(M.exitWeight z.1*A.val z) ∂M.spaceTime μ) := by
      apply integral_congr_ae
      filter_upwards [M.inlet_rep μ v,A.rep (M.spaceTime μ)] with z b c
      change ⟪M.inlet μ v z,A.vec _ z⟫=_
      rw [RCLike.inner_apply,b,c,map_mul,exitWeight,Complex.conj_ofReal]
      ring
    _=_ := by
      rw [integral_prod_symm _ m]
      apply integral_congr_ae
      filter_upwards [((M.slotSample K μ false f).atX M.T).rep μ] with x hx
      rw [integral_const_mul,RCLike.inner_apply]
      change _=((M.slotSample K μ false f).atX M.T).vec μ x*conj (v x)
      rw [hx,mul_comm _ (conj (v x)),←e]
      rfl

end Model

end UV.OpticalMoment
