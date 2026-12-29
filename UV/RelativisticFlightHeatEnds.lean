import UV.RelativisticFlightChannel

/-! The moving readout multiplies each differentiated symbol by the actual square root of the transverse covariance. One pulse per mark comes from differentiating the symbol. -/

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
open UV.FixedShell
variable {d:ℕ}

namespace FlightEnd
variable {M} (a:M.FlightEnd n)
def atHop (p:M.Path) (t:ℝ) (z:Modes Photon n):=
  a.signed ((√(M.lineT (z a.i)):ℂ)*M.sampleAt p (z a.i) t)
theorem hop_size (p:M.Path) (t:ℝ) (z:Modes Photon n):
    ‖(M.pulse (p.val t):ℂ)*a.atHop p t z‖=M.trans (p.val t) (z a.i):=by
  have r:0≤M.pulse (p.val t):=rpow_nonneg (abs_nonneg _) _
  rw [norm_mul,atHop,a.signed_norm,norm_mul,M.flightSample_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg r,Real.norm_of_nonneg (sqrt_nonneg _),trans,neg_mul,aperture,mul_comm (√_),
    mul_assoc]
theorem atHop_m {Y:Type} [MeasurableSpace Y] {p:Y→M.Path} {t:Y→ℝ} {z:Y→Modes Photon n}
    (b:Measurable p) (c:Measurable t) (e:Measurable z):
    Measurable (fun y=>a.atHop (p y) (t y) (z y)):=by
  have h:Measurable (fun y=>z y a.i):=(measurable_pi_apply a.i).comp e
  exact a.signed_m ((Complex.continuous_ofReal.measurable.comp (M.lineT_m h).sqrt).mul
    (M.flightSample_m b c h))
end FlightEnd

def atHops (l:List (M.FlightEnd n)) (p:M.Path) (t:ℝ) (z:Modes Photon n):=
  (l.map (fun a=>a.atHop p t z)).prod
theorem atHops_m (l:List (M.FlightEnd n))
    {Y:Type} [MeasurableSpace Y] {p:Y→M.Path} {t:Y→ℝ} {z:Y→Modes Photon n}
    (b:Measurable p) (c:Measurable t) (e:Measurable z):
    Measurable (fun y=>M.atHops l (p y) (t y) (z y)):=by
  induction l with
  | nil=>exact measurable_const
  | cons a l ih=>exact (a.atHop_m b c e).mul ih

theorem atHops_pay (l:List (M.FlightEnd n)) (p:M.Path) (hp:M.inside p) (w:Gap.envelope p≠⊤)
    {t:ℝ} (ht:t∈Icc 0 M.T) (z:Modes Photon n):
    ‖(M.pulse (p.val t):ℂ)^l.length * M.atHops l p t z‖≤M.amount p hp w z (M.hopTicket l):=by
  induction l with
  | nil=>simp [atHops,hopTicket,M.amount_unit]
  | cons a l ih=>
    rw [show M.atHops (a::l) p t z=a.atHop p t z*M.atHops l p t z from rfl,
      List.length_cons,pow_succ',mul_mul_mul_comm,norm_mul,a.hop_size,
      hopTicket,M.amount_join,M.amount_end,one_mul]
    exact mul_le_mul (M.flightRoof_covers p hp w ht _).1 ih (norm_nonneg _) (M.flightRoof_nn ..)

end Model

end UV.OpticalMoment
