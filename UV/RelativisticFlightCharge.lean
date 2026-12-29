import UV.RelativisticFlightOccupation

/-! All temporal moments for the moving Fourier readout on a charged interval. The 1/|p| factor belongs to one end of the full Coulomb square. -/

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

theorem charge_primitive {s u:ℝ} (hs:0≤s) (hu:u≤M.T) (z:Photon) {t:ℝ} (ht:t∈Icc 0 M.T):
    ‖Flight.primitive M.T (M.chargeAt P s u z) t‖≤
      2*M.flightRoof P hp w z/L (M.momentum z.1):=by
  have v:=M.flightRoof_nn P hp w z
  have k:=L_pos (M.momentum z.1)
  by_cases l:s≤u
  · rw [M.gate_int s hu,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases j:z.1=0
    · have m:M.momentum 0=0:=by ext i;simp [momentum,orderedTorusMomentum]
      rw [j,m,norm_zero,div_zero]
      exact div_nonneg (by positivity) (L_pos _).le
    have bound (x:ℝ) (h:x∈Icc 0 M.T):
        ‖M.primitive P x z‖/‖M.momentum z.1‖≤M.flightRoof P hp w z/L (M.momentum z.1):=by
      rw [le_div_iff₀ k,mul_comm]
      simpa only [coulomb,if_neg j] using (M.flightRoof_covers P hp w h z).2.2
    have f:max t s∈Icc 0 M.T:=⟨le_max_of_le_right hs,max_le ht.2 (l.trans hu)⟩
    refine (div_le_div_of_nonneg_right (norm_sub_le ..) (norm_nonneg _)).trans ?_
    rw [add_div,two_mul,add_div]
    exact add_le_add (bound _ ⟨le_max_of_le_right f.1,max_le hu f.2⟩) (bound _ f)
  simp only [Flight.primitive,chargeAt,gateAt,Ioc_eq_empty_of_le (le_of_not_ge l),
    indicator_empty,zero_div,integral_zero,norm_zero]
  positivity

def chargePrice (n:ℕ):=timePrice n M.T*2^(2*n)
theorem chargePrice_nn (n:ℕ):0≤M.chargePrice n:=mul_nonneg (timePrice_nn ..) (by positivity)

theorem charge_moment {s u m:ℝ} (hm:0<m) (hs:0≤s) (hu:u≤M.T) (z:Photon) {n:ℕ} (hn:0<n):
    (∫⁻ f,‖M.flightCharge P s u z f‖ₑ^(2*n) ∂Flight.law m M.T)≤
      ENNReal.ofReal (M.chargePrice n*(M.flightRoof P hp w z)^(2*n)):=by
  refine (temporal_even hm M.ht (M.momentum z.1) (M.chargeAt_m P s u z) (M.chargeAt_i P s u z)
    (fun _ h=>M.charge_primitive P hp w hs hu z h) hn).trans_eq ?_
  rw [←L,div_mul_cancel₀ _ (L_pos _).ne',mul_pow,←mul_assoc];rfl

end Model

end UV.OpticalMoment
