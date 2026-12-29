import UV.RelativisticFlightRow

/-! Five dyadic levels per step of the minimum depth absorb the square of the path modulus loss and the three spatial powers together. -/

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

include hp in
theorem travel_absorb (n:ℕ) (hn:peak P≤(2:ℝ)^n) :
    M.topTail P (5*n)*(8*M.spaceCost*peak P^3)≤highC*M.T*(1+2*holder P)^2*(8*M.spaceCost) := by
  have o:=M.peak_one P hp
  have z:=peak_pos M.ht P
  have y:=holder_nn P
  have a:=M.spaceCost_nn
  have u:=M.ht
  have q:=high_nn
  have b:M.timeSlots.peakPrice P≤peak P*(1+2*holder P):=by
    unfold peakPrice
    nlinarith
  have l:(peak P)^5*(1/2:ℝ)^(5*n)≤1:=by
    rw [div_pow,one_pow,←div_eq_mul_one_div,div_le_one (by positivity),mul_comm 5 n,pow_mul]
    exact pow_le_pow_left₀ z.le hn 5
  rw [topTail]
  calc
    _≤highC*M.T*(peak P*(1+2*holder P))^2*(1/2:ℝ)^(5*n)*(8*M.spaceCost*peak P^3):=by
      gcongr
      exact zero_le_one.trans (M.timeSlots.peakPrice_one P)
    _=highC*M.T*(1+2*holder P)^2*(8*M.spaceCost)*((peak P)^5*(1/2:ℝ)^(5*n)):=by ring
    _≤_:=mul_le_of_le_one_right (by positivity) l

def movingRate (n:ℕ):=50*((5*n:ℕ):ℝ)^2*(2*π*M.spaceCost*M.B P)+
    highC*M.T*(1+2*holder P)^2*(8*M.spaceCost)

theorem moving_estimate (n:ℕ) (hn:peak P≤(2:ℝ)^n) :
    (∫⁻ z,M.flying P hp w (5*n) z ∂photonLaw)≤ENNReal.ofReal (M.movingRate P n) := by
  have a:=M.spaceCost_nn
  have c:=M.B_nonneg P
  have u:=M.ht
  have q:=high_nn
  refine (M.flight_raw P hp w (5*n)).trans ?_
  rw [movingRate,ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul
    (by positivity),←ENNReal.ofReal_mul (M.topTail_nn P _)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (M.travel_absorb P hp n hn))

end Model

end UV.OpticalMoment
