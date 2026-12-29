import UV.RelativisticFlightMaximal
import UV.RelativisticFlightSharp
import UV.RelativisticFlightLocalMoment
import UV.RelativisticFlightFeatureMoments

/-! Weighted Coulomb spatial sum after paying the moving phase loss twice. This line already converges with the additive inverse cube of the aperture alone. -/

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
open AllStrength
variable {n:ℕ}

variable (P:M.Path)
def inverseCube:=∫⁻ t,ENNReal.ofReal ((M.aperture P t)⁻¹^3) ∂M.slab
theorem inverseCube_bound (hp:M.inside P):
    M.inverseCube P≤ENNReal.ofReal (M.a⁻¹^3*M.B P):=by
  rw [inverseCube,ENNReal.ofReal_mul (by have l:=M.ha;positivity),←M.demand_total,
    ←lintegral_const_mul _ (M.demand_m P).ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  rw [←ENNReal.ofReal_mul (by have l:=M.ha;positivity)]
  exact ENNReal.ofReal_le_ofReal
    (M.width_cube (P.property _ (Ioc_subset_Icc_self h)) (hp _ (Ioc_subset_Icc_self h)))

theorem flight_coulomb :
    (∑' k,M.flightK k*(∫⁻ t,M.row P k t ∂M.slab))≤
      ENNReal.ofReal M.travelC * M.inverseCube P:=by
  have e (k:Site):M.flightK k*(∫⁻ t,M.row P k t ∂M.slab)=
      ∫⁻ t,M.flightK k*M.row P k t ∂M.slab:=by rw [lintegral_const_mul _ (M.row_m P k)]
  simp_rw [e]
  rw [←lintegral_tsum (f:=fun k t=>M.flightK k*M.row P k t)
    (fun k=>(measurable_const.mul (M.row_m P k)).aemeasurable),inverseCube,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
  rw [←ENNReal.ofReal_mul M.travelC_nn]
  exact M.paid_rows (M.width_pos (P.property _ (Ioc_subset_Icc_self h)))

end Model

end UV.OpticalMoment
