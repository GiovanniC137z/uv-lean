import UV.RelativisticFlightColumns

/-! Multiply the actual Coulomb row by the flight cost before integrating over time. The high-frequency remainder only sees the path minimum. -/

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

def spaceCost:=M.travelC*M.a⁻¹^3
theorem spaceCost_nn:0≤M.spaceCost:=mul_nonneg M.travelC_nn (pow_nonneg (inv_nonneg.mpr M.ha.le) _)

include hp in
theorem flight_row {t:ℝ} (ht:t∈Ioc 0 M.T):
    (∑' k,M.flightK k*M.row P k t)≤ENNReal.ofReal M.spaceCost*ENNReal.ofReal (M.demand P t):=by
  have a:=P.property _ (Ioc_subset_Icc_self ht)
  refine (M.paid_rows (M.width_pos a)).trans ?_
  rw [←ENNReal.ofReal_mul M.spaceCost_nn,spaceCost,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (M.width_cube a (hp _ (Ioc_subset_Icc_self ht))) M.travelC_nn)

include hp in
theorem flight_signal:
    (∑' k,M.flightK k*(ENNReal.ofReal (2*π)*∫⁻ t,M.row P k t ∂M.slab))≤
    ENNReal.ofReal (2*π*M.spaceCost*M.B P):=by
  have e (k:Site):M.flightK k*(ENNReal.ofReal (2*π)*∫⁻ t,M.row P k t ∂M.slab)=
      ENNReal.ofReal (2*π)*(∫⁻ t,M.flightK k*M.row P k t ∂M.slab):=by
    rw [lintegral_const_mul _ (M.row_m P k),mul_left_comm]
  simp_rw [e]
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (f:=fun k t=>M.flightK k*M.row P k t)
    (fun k=>(measurable_const.mul (M.row_m P k)).aemeasurable),mul_assoc (2*π),
    ENNReal.ofReal_mul (p:=2*π) (by positivity),ENNReal.ofReal_mul M.spaceCost_nn,←M.demand_total,
    ←lintegral_const_mul _ (M.demand_m P).ennreal_ofReal]
  exact mul_le_mul' le_rfl (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono
    fun _ h=>M.flight_row P hp h))

theorem flight_peak:
    (∑' k,M.flightK k*M.timeSlots.uniformRow P k)≤
    ENNReal.ofReal (8*M.spaceCost*peak P^3):=by
  have a:=M.ha
  have b:=least_pos M.ht P
  refine (M.paid_rows (half_pos (mul_pos a b))).trans_eq ?_
  congr 1
  rw [spaceCost,peak]
  field_simp
  ring

def flying (n:ℕ) (z:Photon):=M.flightK z.1*M.deepScalar P hp w n z

theorem flying_m (n:ℕ):Measurable (M.flying P hp w n):=
  ((measurable_of_countable M.flightK).comp measurable_fst).mul (M.deepScalar_m P hp w n)

theorem flight_raw (n:ℕ):
    (∫⁻ z,M.flying P hp w n z ∂photonLaw)≤
      ENNReal.ofReal (50*(n:ℝ)^2)*ENNReal.ofReal (2*π*M.spaceCost*M.B P) +
      ENNReal.ofReal (M.topTail P n)*ENNReal.ofReal (8*M.spaceCost*peak P^3):=by
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  have l (k:Site):(∫⁻ ν:ℝ,M.flying P hp w n (k,ν))≤
      ENNReal.ofReal (50*(n:ℝ)^2)*(M.flightK k*(ENNReal.ofReal (2*π)*∫⁻ t,M.row P k t ∂M.slab))+
      ENNReal.ofReal (M.topTail P n)*(M.flightK k*M.timeSlots.uniformRow P k):=by
    simp only [flying]
    rw [lintegral_const_mul' _ _ (show M.flightK k≠⊤ from ENNReal.ofReal_ne_top)]
    refine (mul_le_mul' le_rfl (M.deep_row P hp w n k)).trans_eq ?_
    rw [mul_add];ac_rfl
  refine (ENNReal.tsum_le_tsum l).trans ?_
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left
    (a:=ENNReal.ofReal (M.topTail P n))]
  exact add_le_add (mul_le_mul' le_rfl (M.flight_signal P hp))
    (mul_le_mul' le_rfl (M.flight_peak P))

end Model

end UV.OpticalMoment
