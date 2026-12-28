import UV.ExchangeDepthPowersOfCharge
import UV.ExchangeDepthCharts

/-! The true Taylor factorial and the contractible sector. Radius cutoffs are compared to a logarithm on the same geometric grid. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

variable (M : Model)

theorem log_scale {R : ℝ} (p : 0<R) (n : ℕ) :
    Real.log (R/radius R n)=(n:ℝ)*Real.log 2 := by
  rw [radius,show R/(R*(1/2:ℝ)^n)=(2:ℝ)^n by rw [div_pow,one_pow]; field_simp,
    Real.log_pow]

theorem log_amount {c : ℝ≥0∞} (p : 0<c) {R : ℝ} (hR : 0<R) :
    ∃ C>0,∀ n : ℕ,ENNReal.ofReal (C*Real.log (R/radius R n)) ≤ n • c := by
  let d := min c 1
  have pd : 0<d := lt_min p zero_lt_one
  have fd : d≠⊤ := ne_of_lt ((min_le_right c 1).trans_lt ENNReal.one_lt_top)
  have q := ENNReal.toReal_pos pd.ne' fd
  have b : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨d.toReal / Real.log 2,div_pos q b,?_⟩
  intro n
  rw [log_scale hR,show d.toReal/Real.log 2*(n*Real.log 2)=n*d.toReal by field_simp,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal fd,nsmul_eq_mul]
  exact mul_le_mul_left' (min_le_left _ _) _

def coeffSize (f : Bool) (j : ℕ) (q : Cross M.T) :=
  ENNReal.ofReal ‖coefficient (quad M (testWave M) f) j (critical j) q‖

theorem factorial_mass (f : Bool) {j : ℕ} (hj : Even j) (S : Set (Cross M.T)) :
    (∫⁻ q in S,coeffSize M f j q ∂crossLaw M.ht M.L) =
    ENNReal.ofReal ((↑(critical j).factorial:ℝ)⁻¹) *
      (∫⁻ q in S,marked M.ht M.L M.κ M.m M.ℓ j f q ∂crossLaw M.ht M.L) := by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro q
  rw [coeffSize,coefficient_norm _ hj,div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),quad_bare]

theorem logarithmic {j : ℕ} (hj : Even j) :
    ∃ R>0, ∃ C>0, ∀ f : Bool,
      (∀ n : ℕ, ENNReal.ofReal (C*Real.log (R/radius R n)) ≤
        ∫⁻ q in truncated M.T R n,coeffSize M f j q ∂crossLaw M.ht M.L) ∧
      (∫⁻ q in contractible M.T,coeffSize M f j q ∂crossLaw M.ht M.L)=⊤ := by
  obtain ⟨R,p,c,hc,h⟩ := crossed_diverges M.ht M.hL M.hk M.hm M.ℓ j
  let w := ENNReal.ofReal ((↑(critical j).factorial:ℝ)⁻¹)
  have hw : 0<w := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨C,hC,g⟩ := log_amount (ENNReal.mul_pos hw.ne' hc.ne') p
  refine ⟨R,p,C,hC,fun f => ⟨fun n => ?_,?_⟩⟩
  · rw [factorial_mass M f hj]
    refine (g n).trans ?_
    rw [nsmul_eq_mul, mul_left_comm,←nsmul_eq_mul]
    exact mul_le_mul_left' ((h f).1 n) _
  · rw [factorial_mass M f hj,(h f).2.1,ENNReal.mul_top hw.ne']

end UV.BandExchange
