import UV.RelativisticFlightChain

/-! The absolute bound keeps the flight variables at fixed hopping order. Its averaged counterpart gives the very same endpoint factors for charged space-time kernels. -/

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

variable (l:List (M.FlightEnd n)) (rev:Bool) {m:ℝ} (s u:ℝ) (k x r:S)
    (P:M.Path) (z:Modes Photon n)
def averageTrip (m:ℝ) (s u:ℝ) (k x r:S) (P:M.Path) (z:Modes Photon n):=
    ∫ f,M.markedTrip l rev m s u k x r P z f ∂Flight.law m M.T

theorem trip_cost (hm:0<m) (hp:M.inside P) (w:Gap.envelope P≠⊤):
    (∫⁻ f,‖M.markedTrip l rev m s u k x r P z f‖ₑ ∂Flight.law m M.T)≤
      ENNReal.ofReal (exp (-m*|u-s|)*M.amount P hp w z (M.flightTicket 1 l)):=by
  have a:=M.onTrack_moment l rev P hp w hm (M.clip_in (min s u)).1
    (M.clip_in (max s u)).2 z zero_lt_one
  simp only [pow_one] at a
  have e (f):‖M.phaseTrip rev s u x f‖ₑ=1:=by
    rw [←ofReal_norm_eq_enorm,phaseTrip,cis_norm,ENNReal.ofReal_one]
  simp only [markedTrip,enorm_mul,e,mul_one]
  rw [lintegral_const_mul' _ _ enorm_ne_top,←ofReal_norm_eq_enorm,Complex.norm_real,
    Real.norm_of_nonneg (show 0≤M.intervalFactor m s u k r from exp_nonneg _),
    ENNReal.ofReal_mul (exp_nonneg _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (M.interval_le m s u k r)) a

theorem trip_int (hm:0<m) (hp:M.inside P) (w:Gap.envelope P≠⊤):
    Integrable (M.markedTrip l rev m s u k x r P z) (Flight.law m M.T):=by
  have g:Measurable (M.markedTrip l rev m s u k x r P z):=
    M.trip_m l rev (s:=fun _=>s) (u:=fun _=>u) (m:=fun _=>m) (k:=fun _=>k) (x:=fun _=>x)
      (r:=fun _=>r) (P:=fun _=>P) (z:=fun _=>z) measurable_const measurable_const
      measurable_const measurable_const measurable_const measurable_const measurable_const
      measurable_const measurable_id
  exact ⟨g.aestronglyMeasurable,(M.trip_cost l rev s u k x r P z hm hp w).trans_lt
    ENNReal.ofReal_lt_top⟩

theorem trip_avg (hm:0<m) (hp:M.inside P) (w:Gap.envelope P≠⊤):
    ‖M.averageTrip l rev m s u k x r P z‖≤
      exp (-m*|u-s|)*M.amount P hp w z (M.flightTicket 1 l):=by
  have g:=M.trip_cost l rev s u k x r P z hm hp w
  rw [←ofReal_integral_norm_eq_lintegral_enorm (M.trip_int l rev s u k x r P z hm hp w),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (exp_nonneg _) (M.amount_nn ..))] at g
  exact (norm_integral_le_integral_norm _).trans g

end Model

end UV.OpticalMoment
