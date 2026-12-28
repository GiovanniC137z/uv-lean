import UV.ExchangeDepthGroundPair

/-! Every even power of a neutral radial increment has the short-time Brownian scaling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.pair_interior from UV.NeutralTipHeatIncrement

theorem moment_integrable {t : ℝ} (ht : 0<t) (p : ℕ) :
    Integrable (fun x : ℝ×ℝ => |x.1-x.2|^p) (neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  apply Integrable.of_bound (C:=1) (by fun_prop)
  filter_upwards [UV.OpticalPairVolume.pair_interior t] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by constructor <;>
    linarith only [hx.1.1,hx.1.2,hx.2.1,hx.2.2]))

theorem power_estimate (z : ℝ) {t : ℝ} (ht : 0<t) (m : ℕ) :
    |z|^(2*m) ≤ (↑(2*m).factorial:ℝ)*t^m*(exp ((√t)⁻¹*z)+exp (-((√t)⁻¹)*z)) := by
  have hs := Real.sqrt_pos.mpr ht
  let a := (√t)⁻¹
  have ha : 0<a := by unfold a; positivity
  have h := Real.pow_div_factorial_le_exp (abs_nonneg (a*z)) (2*m)
  have h₁ : exp |a*z| ≤ exp (a*z)+exp (-a*z) := by
    rw [neg_mul]
    rcases le_total 0 (a*z) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_nonneg _)
    · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_nonneg _)
  replace h := (div_le_iff₀ (by positivity : (0:ℝ)<(↑(2*m).factorial:ℝ))).mp (h.trans h₁)
  rw [abs_mul,abs_of_pos ha,mul_pow,show a^(2*m)=(t^m)⁻¹ by
    rw [pow_mul]; unfold a; rw [inv_pow,Real.sq_sqrt ht.le,inv_pow],inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by dsimp [a]; ring)

def expBudget (T : ℝ) :=
  exp (T*groundE)/normSq * (‖neutralRegularMode‖*(exp 2*‖neutralRegularMode‖))

theorem expBudget_nonnegative (T : ℝ) : 0≤expBudget T :=
  mul_nonneg (div_nonneg (exp_nonneg _) normSq_nonneg) (by positivity)

theorem moment_bound (T : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 0<t → t≤T →
      (∫ x,|x.1-x.2|^(2*m) ∂neutralGroundPairLaw t) ≤ C*t^m := by
  have hC := expBudget_nonnegative T
  refine ⟨(↑(2*m).factorial:ℝ)*(expBudget T+expBudget T),by positivity,?_⟩
  intro t ht hT
  let a := (√t)⁻¹
  have aux (b : ℝ) (hb : b^2=t⁻¹) :
      (∫ x,exp (b*(x.1-x.2)) ∂neutralGroundPairLaw t) ≤ expBudget T := by
    apply (exponential_moment ht b).trans
    rw [hb,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
    have g : 0≤groundE := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT g)) normSq_nonneg) (by positivity)
  have e : a^2=t⁻¹ := by dsimp [a]; rw [inv_pow,Real.sq_sqrt ht.le]
  have bd := integral_mono (moment_integrable ht (2*m))
    (((exp_integrable ht a).add (exp_integrable ht (-a))).const_mul ((↑(2*m).factorial:ℝ)*t^m))
    (fun x => power_estimate (x.1-x.2) ht m)
  simp only [Pi.add_apply] at bd
  rw [integral_const_mul,integral_add (exp_integrable ht a) (exp_integrable ht (-a))] at bd
  exact bd.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (aux a e) (aux (-a) ((neg_sq a).trans e))) (by positivity)).trans_eq (by ring))

end UV.BandExchange
