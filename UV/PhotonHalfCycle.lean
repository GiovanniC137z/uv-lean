import UV.PhotonHalfVariance

/-! The one-cycle absolute coefficient bound uses the full charge-cycle
variation measure. The unit-disk phase also allows its polar sign. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped RealInnerProductSpace
namespace UV.PhotonHalf

def coef (v : ℝ) (n : ℕ) := (-v/2)^n/n.factorial

theorem power (e v : ℝ) :
    HasSum (fun n => coef v n * e^(2*n)) (exp (-e^2*v/2)) := by
  rw [Real.exp_eq_exp_ℝ]
  apply (NormedSpace.expSeries_div_hasSum_exp ℝ _).congr_fun
  intro n
  unfold coef
  rw [show -e^2*v/2=(-v/2)*(e^2) by ring,mul_pow,pow_mul]
  ring

theorem cycle {A : Type*} [MeasurableSpace A] {ν : Measure A}
    {phase : A → ℂ} {v s : A → ℝ} {L : ℝ} {n : ℕ}
    (hm : AEStronglyMeasurable phase ν) (hv : AEStronglyMeasurable v ν)
    (hp : ∀ᵐ a ∂ν,‖phase a‖≤1) (hb : ∀ᵐ a ∂ν,0≤v a ∧ v a ≤ C L * (s a)^2)
    (hi : Integrable (fun a => (s a)^(2*n)) ν) :
    Integrable (fun a => phase a * (coef (v a) n : ℂ)) ν ∧
    ‖∫ a, phase a * (coef (v a) n : ℂ) ∂ν‖ ≤
      C L^n/(2^n*n.factorial) * ∫ a, (s a)^(2*n) ∂ν := by
  have h := hi.const_mul (C L^n/(2^n*n.factorial))
  have hh : ∀ᵐ a ∂ν, ‖phase a * (coef (v a) n : ℂ)‖ ≤
      C L^n/(2^n*n.factorial) * (s a)^(2*n) := by
    filter_upwards [hp,hb] with a ha ht
    rw [norm_mul,Complex.norm_real]
    refine (mul_le_of_le_one_left (norm_nonneg _) ha).trans ?_
    rw [coef,norm_div,norm_pow,norm_div,norm_neg,norm_of_nonneg ht.1,norm_of_nonneg
      (by norm_num : (0:ℝ)≤2),norm_of_nonneg (by positivity : (0:ℝ)≤n.factorial),div_pow]
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_pow,pow_mul]
    ring
  have hc : Continuous (fun t => (coef t n : ℂ)) := by unfold coef; fun_prop
  refine ⟨h.mono' (hm.mul (hc.comp_aestronglyMeasurable hv)) hh,
    (norm_integral_le_of_norm_le h hh).trans_eq ?_⟩
  rw [integral_const_mul]

end UV.PhotonHalf
