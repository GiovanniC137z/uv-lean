import UV.RelativisticFlightTowerJourney

/-! Absolute flight integrability before averaging. The bound is uniform over all positive masses, including the whole collar spectrum. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

variable (l:List (M.FlightEnd n)) (rev:Bool) {m:ℝ} (s u:ℝ) (k x r:S)
    (z:Modes Photon n)
def average (m:ℝ) (s u:ℝ) (k x r:S) (z:Modes Photon n):=
    ∫ f,journey M l rev m s u k x r z f ∂Flight.law m M.T

theorem trip_cost (hm:0<m) {a:ℝ} (p:0<a) (ha:a≤(bill M 1 l).gain):
    (∫⁻ f,‖journey M l rev m s u k x r z f‖ₑ ∂Flight.law m M.T)≤
      ENNReal.ofReal (exp (-m*|u-s|)*(bill M 1 l).due M a z):=by
  have t:=shared M l rev (s:=M.early s u) (u:=M.late s u) hm z zero_lt_one p ha
  simp only [pow_one] at t
  have e (f):‖M.phaseTrip rev s u x f‖ₑ=1:=by
    rw [←ofReal_norm_eq_enorm,phaseTrip,cis_norm,ENNReal.ofReal_one]
  simp only [journey,enorm_mul,e,mul_one]
  rw [lintegral_const_mul' _ _ enorm_ne_top,←ofReal_norm_eq_enorm,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤M.intervalFactor m s u k r from exp_nonneg _),
    ENNReal.ofReal_mul (exp_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (M.interval_le m s u k r)) t

theorem trip_int (hm:0<m) {a:ℝ} (p:0<a) (ha:a≤(bill M 1 l).gain):
    Integrable (journey M l rev m s u k x r z) (Flight.law m M.T):=by
  have g:Measurable (journey M l rev m s u k x r z):=
    trip_m M l rev (s:=fun _=>s) (u:=fun _=>u) (m:=fun _=>m) (k:=fun _=>k) (x:=fun _=>x)
      (r:=fun _=>r) (z:=fun _=>z) measurable_const measurable_const
      measurable_const measurable_const measurable_const measurable_const
      measurable_const measurable_id
  exact ⟨g.aestronglyMeasurable,(trip_cost M l rev s u k x r z hm p ha).trans_lt
    ENNReal.ofReal_lt_top⟩

theorem trip_avg (hm:0<m) {a:ℝ} (p:0<a) (ha:a≤(bill M 1 l).gain):
    ‖average M l rev m s u k x r z‖≤
      exp (-m*|u-s|)*(bill M 1 l).due M a z:=by
  have g:=trip_cost M l rev s u k x r z hm p ha
  rw [←ofReal_integral_norm_eq_lintegral_enorm (trip_int M l rev s u k x r z hm p ha),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_nonneg _) (Fee.paid ..))] at g
  exact (norm_integral_le_integral_norm _).trans g

end Visits
end Tower
end Model
end UV.OpticalMoment
