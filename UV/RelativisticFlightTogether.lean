import UV.RelativisticFlightLedger

/-! All marked factors on one flight share the very same path, including a photon contracted between two insertions in the same exponential. The induction doubles the exponent, without using independence. -/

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

def onTrack (l:List (M.FlightEnd n)) (rev:Bool) (p:M.Path) (s u:ℝ)
    (z:Modes Photon n) (f:Flight.Track):=
  (l.map (fun d=>d.field rev p s u z f)).prod

theorem onTrack_m (l:List (M.FlightEnd n)) (rev:Bool)
    {Y:Type} [MeasurableSpace Y] {z:Y→Modes Photon n} {p:Y→M.Path} {s u:Y→ℝ}
    {f:Y→Flight.Track} (a:Measurable p) (b:Measurable s) (c:Measurable u)
    (r:Measurable z) (e:Measurable f):
    Measurable (fun y=>M.onTrack l rev (p y) (s y) (u y) (z y) (f y)):=by
  induction l with
  | nil=>exact measurable_const
  | cons d l ih=>exact (d.field_m rev a b c r e).mul ih

theorem onTrack_moment (l:List (M.FlightEnd n)) (rev:Bool)
    (P:M.Path) (hp:M.inside P) (w:Gap.envelope P≠⊤) {s u m:ℝ}
    (hm:0<m) (hs:0≤s) (hu:u≤M.T) (z:Modes Photon n) {q:ℕ} (hq:0<q):
    (∫⁻ f,‖M.onTrack l rev P s u z f‖ₑ^q ∂Flight.law m M.T)≤
      (ENNReal.ofReal (M.amount P hp w z (M.flightTicket q l)))^q:=by
  induction l generalizing q with
  | nil=>simp [onTrack,flightTicket,M.amount_unit]
  | cons d l ih=>
    have a:Measurable (d.field rev P s u z):=
      d.field_m rev (p:=fun _=>P) (s:=fun _=>s) (u:=fun _=>u) (z:=fun _=>z)
        measurable_const measurable_const measurable_const measurable_const measurable_id
    have b:Measurable (M.onTrack l rev P s u z):=
      M.onTrack_m l rev (p:=fun _=>P) (s:=fun _=>s) (u:=fun _=>u) (z:=fun _=>z)
        measurable_const measurable_const measurable_const measurable_const measurable_id
    have e (f):M.onTrack (d::l) rev P s u z f=d.field rev P s u z f*M.onTrack l rev P s u z f:=rfl
    simp_rw [e,enorm_mul,mul_pow]
    rw [flightTicket,M.amount_join,ENNReal.ofReal_mul (M.amount_nn ..),M.amount_end,mul_pow]
    apply two_squares (a.enorm.pow_const q) (b.enorm.pow_const q)
    · simp_rw [←pow_mul,mul_comm q 2]
      exact d.field_even rev P hp w hm hs hu z hq
    · simp_rw [←pow_mul,mul_comm q 2]
      exact ih (by omega)

end Model

end UV.OpticalMoment
