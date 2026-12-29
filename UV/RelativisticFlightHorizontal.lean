import UV.RelativisticFlightSpending
import UV.RelativisticFlightCovering

/-! Full raised transverse Wilson mark and all of its even moments under the exact Poisson law. Only modes with nonzero spatial momentum are retained. -/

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

def flightTrans (P:M.Path) (s u:ℝ) (z:Photon) (e:S) (f:Track):=
    (√(M.lineT z):ℂ)*current (M.momentum z.1) e (fun x=>M.gateAt P s u z x.1) f

theorem flightTrans_split (s u:ℝ) (z:Photon) (e:S) (f:Track):
    M.flightTrans P s u z e f=(M.sky P z:ℂ)*
      ((L (M.momentum z.1):ℂ)*current (M.momentum z.1) e (M.scaledAt P s u z) f):=by
  unfold flightTrans scaledAt sky
  rw [current_mul,Real.exp_neg]
  push_cast
  have h: (L (M.momentum z.1):ℂ)≠0:=by exact_mod_cast (L_pos _).ne'
  have l:(exp (M.shade P*‖M.momentum z.1‖):ℂ)≠0:=by exact_mod_cast (exp_pos _).ne'
  field_simp

def flightPrice (n:ℕ) (P:M.Path):=pairPrice n (M.spanMax P) (M.spanCost P)

theorem flightPrice_afford (n:ℕ):M.Affordable (M.flightPrice n):=by
  have f:=((M.fixed_afford (show (0:ℝ)≤2 by norm_num)).mul M.maxAfford).pow (2*n)
  have g:=(f.mul (M.fixed_afford (Nat.cast_nonneg (α:=ℝ) (2*n).factorial))).mul
    ((M.fixed_afford (show (0:ℝ)≤4 by norm_num)).mul M.spanAfford)
  have u : M.flightPrice n=fun p=>(2*M.spanMax p)^(2*n)*((2*n).factorial:ℝ)*(4*M.spanCost p):=
    funext fun p=>(pair_cost n _ _ (M.spanAfford.2.1 p)).1
  rw [u];exact g

theorem flight_moment {s u m:ℝ} (hm:0<m) (hs:0≤s) (hu:u≤M.T) (z:Photon) {e:S} (h:‖e‖≤1)
    (o:⟪M.momentum z.1,e⟫=0) {n:ℕ} (hn:0<n):
    (∫⁻ f,‖M.flightTrans P s u z e f‖ₑ^(2*n) ∂Flight.law m M.T)≤
      ENNReal.ofReal (M.flightPrice n P*(M.flightRoof P hp w z)^(2*n)):=by
  by_cases l:z.1=0
  · simp [flightTrans,lineT,l,hn.ne']
  have c:=normalized_current hm h o M.hd (ordered_torus_gap M.hd M.gap l)
    (M.scaledAt_m P s u z) (fun x=>(M.scaledAt_bound P s u z hp hs hu x).1)
    (M.spanAfford.2.1 P) (M.span_bound P).1 (M.span_bound P).2
    (M.span_pay P hp hs hu z) hn
  simp_rw [M.flightTrans_split,enorm_mul,mul_pow]
  simp_rw [enorm_mul,mul_pow] at c
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top enorm_ne_top),←ofReal_norm_eq_enorm,
    Complex.norm_real,Real.norm_of_nonneg (M.sky_nn P z),←ENNReal.ofReal_pow (M.sky_nn P z),
    mul_comm (M.flightPrice n P),ENNReal.ofReal_mul (pow_nonneg (M.flightRoof_nn P hp w z) _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (M.sky_nn P z)
    (M.flightRoof_covers P hp w (left_mem_Icc.mpr M.ht.le) z).2.1 _)) c

end Model

end UV.OpticalMoment
