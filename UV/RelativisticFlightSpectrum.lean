import UV.RelativisticFlightShade
import UV.OpticalEndpointBundleRay

/-! One photon envelope at fixed normal path, uniform in all charged trajectories after taking moments and in every pair of interval endpoints. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
variable (P:M.Path) (hp:M.inside P) (w:Gap.envelope P≠⊤)

def travelMass (z:Photon):=M.depthCover (M.levelCount P) z+
    ENNReal.ofReal (exp M.a^2)*M.depthCover (M.levelCount P+1) z+
    M.flying P hp w (5*M.levelCount P) z
def travelLimit (z:Photon):=L (M.momentum z.1)*M.localLimit 1 z+M.sky P z
def flightRoof (z:Photon):=√(min (M.travelMass P hp w z) (ENNReal.ofReal (M.travelLimit P z^2))).toReal
def flightRoofRate:=((M.levelCount P:ℝ)+1)*(4*M.AT)+
    exp M.a^2*(((M.levelCount P:ℝ)+1+1)*(4*M.AT))+M.movingRate P (M.levelCount P)

theorem travel_m : Measurable (M.travelMass P hp w) :=
  ((M.depthCover_m _).add ((M.depthCover_m _).const_mul _)).add (M.flying_m P hp w _)
theorem flightRoof_nn (z:Photon):0≤M.flightRoof P hp w z:=sqrt_nonneg _
theorem flightRoof_m : Measurable (M.flightRoof P hp w) := by
  have k:Measurable (fun z:Photon=>L (M.momentum z.1)):=
    measurable_const.add (M.waveNumber measurable_id)
  have c:Measurable (M.sky P):=
    ((((M.waveNumber measurable_id).const_mul _).neg.exp).div k).mul (M.lineT_m measurable_id).sqrt
  exact ((M.travel_m P hp w).min ((((k.mul (M.localLimit_m 1)).add c).pow_const
    (2:ℕ)).ennreal_ofReal)).ennreal_toReal.sqrt

theorem flightRoof_cost:
    (∫⁻ z,ENNReal.ofReal (M.flightRoof P hp w z^2) ∂photonLaw)≤ENNReal.ofReal (M.flightRoofRate P) :=by
  have a:=M.AT_pos
  have b:=M.spaceCost_nn
  have d:=M.ht
  have h:=high_nn
  have c:=M.B_nonneg P
  refine le_trans (b:=∫⁻ z,M.travelMass P hp w z ∂photonLaw) (lintegral_mono fun z=>?_) ?_
  · rw [flightRoof,Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le.trans (min_le_left _ _)
  unfold travelMass flightRoofRate
  rw [lintegral_add_right _ (M.flying_m P hp w _),lintegral_add_left (M.depthCover_m _),
    lintegral_const_mul _ (M.depthCover_m _),ENNReal.ofReal_add (by positivity)
    (by unfold movingRate;positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _)]
  refine add_le_add (add_le_add (M.depth_integral _) (mul_le_mul' le_rfl ?_))
    (M.moving_estimate P hp w _ (M.level_ge P))
  simpa only [Nat.cast_add_one] using M.depth_integral (M.levelCount P+1)

theorem flightRoof_afford:M.Affordable M.flightRoofRate:=by
  have a:=M.spaceCost_nn
  have b:=M.AT_pos
  have c:=M.ht
  have d:=high_nn
  have x:=M.fixed_afford zero_le_one
  have z:=M.fixed_afford (show 0≤4*M.AT by positivity)
  have y:=(M.level_afford.add x).mul z
  have f:=(M.fixed_afford (sq_nonneg (exp M.a))).mul (((M.level_afford.add x).add x).mul z)
  have h:=x.add ((M.fixed_afford (show (0:ℝ)≤2 by norm_num)).mul M.holder_afford)
  have u:=(M.fixed_afford (show 0≤highC*M.T by positivity)).mul (h.pow 2)
  have v:=(M.fixed_afford (show (0:ℝ)≤5 by norm_num)).mul M.level_afford
  have e:=(M.fixed_afford (show (0:ℝ)≤50 by norm_num)).mul (v.pow 2)
  have q:=(M.fixed_afford (show 0≤2*π*M.spaceCost by positivity)).mul M.B_afford
  unfold flightRoofRate
  simpa only [movingRate,Nat.cast_mul,Nat.cast_ofNat] using
    (y.add f).add ((e.mul q).add (u.mul (M.fixed_afford (show 0≤8*M.spaceCost by positivity))))

end Model

end UV.OpticalMoment
