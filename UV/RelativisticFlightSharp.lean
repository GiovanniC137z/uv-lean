import UV.RelativisticFlightMinimum

/-! Single transverse component without its photon covariance. The exact exponential uses the path minimum. The loss in the additive occupation is an explicit polynomial at each finite real exponent. -/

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

def magneticTrip (P:M.Path) (s u:ℝ) (z:Photon) (e:S):=
  Flight.current (M.momentum z.1) e (fun x=>M.gateAt P s u z x.1)

theorem sharp_transverse {h:ℝ≥0∞} (hh:h≠⊤):
    ∃ n:ℕ,0<n ∧ ∀ (P:M.Path) (r:ℝ),M.lowerLength P r→∀ s u:ℝ,0≤s→u≤M.T→
      ∀ (z:Photon),z.1≠0→∀ e:S,‖e‖≤1→⟪M.momentum z.1,e⟫=0→
      eLpNorm (M.magneticTrip P s u z e) h (Flight.law M.m M.T)≤
        ENNReal.ofReal ((1+M.flightPrice n P)*exp (-(r*‖M.momentum z.1‖/2))/L (M.momentum z.1)):=by
  obtain ⟨n,hn,hp⟩:=finite_even hh
  refine ⟨n,hn,?_⟩
  intro P r l s u hs hu z hz e v o
  let p:=M.momentum z.1
  let G:=fun f=>(L p:ℂ)*Flight.current p e (M.minimumAt P r s u z) f
  have a:Measurable G:=measurable_const.mul (Flight.current_m _ _ (M.minimumAt_m ..))
  have b:(∫⁻ f,‖G f‖ₑ^(2*n) ∂Flight.law M.m M.T)≤
      ENNReal.ofReal (M.flightPrice n P*(1:ℝ)^(2*n)):=by
    rw [one_pow,mul_one]
    exact normalized_current M.hm v o M.hd (ordered_torus_gap M.hd M.gap hz)
      (M.minimumAt_m P r s u z) (fun x=>(M.minimumAt_bound P r s u z l hs hu x).1)
      (M.spanAfford.2.1 P) (M.span_bound P).1 (M.span_bound P).2
      (M.minimum_pay P r l hs hu z) hn
  have c:=lp_from_even a (by omega) hp ((M.flightPrice_afford n).2.1 P) zero_le_one b
  have d:0<L p:=L_pos p
  have e1:M.magneticTrip P s u z e=(↑(exp (-(r*‖p‖/2))/L p):ℂ) • G:=by
    ext1 f
    dsimp only [G,Pi.smul_apply,smul_eq_mul]
    unfold minimumAt magneticTrip
    rw [Flight.current_mul,Real.exp_neg,show r/2*‖M.momentum z.1‖=r*‖p‖/2 from by unfold p;ring]
    have k:(L p:ℂ)≠0:=by exact_mod_cast d.ne'
    have j:(exp (r*‖p‖/2):ℂ)≠0:=by exact_mod_cast (exp_pos _).ne'
    push_cast
    unfold p at *
    field_simp
  rw [e1,eLpNorm_const_smul,←ofReal_norm_eq_enorm,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul' le_rfl c).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold p;ring

end Model

end UV.OpticalMoment
