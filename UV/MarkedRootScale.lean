import UV.MarkedRootCenter

/-! Polynomial vertices versus a translated packet at the thermal scale. -/
noncomputable section
open Real
namespace UV.MarkedRoot

def price (u : ℕ) (a : OSFourSpace) :=
  (2+‖a‖)^u * (exp (1/2) * (exp 1 * ((u+6).factorial:ℝ)))

theorem price_pos (u : ℕ) (a : OSFourSpace) : 0 < price u a := by
  unfold price; positivity

theorem packet_polynomial {x : ℝ} (hx : 0 ≤ x) (u : ℕ) :
    (1+x)^u * exp (-x^2/2) ≤
      exp (1/2) * (exp 1 * ((u+6).factorial:ℝ)) * ((1+x)^6)⁻¹ := by
  have e := polynomial_exp_budget hx zero_lt_one le_rfl (u+6)
  rw [one_mul,one_pow,div_one] at e
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm,←pow_add]
  have ht := exp_le_exp.mpr (by nlinarith [sq_nonneg (x-1)] : -x^2/2 ≤ 1/2+ -x)
  rw [exp_add] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1+x)^(u+6))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (exp_pos _).le

theorem one_center {σ t P Q δ : ℝ} (hs : 0 < σ) (hs1 : σ ≤ 1) (ht : 0 < t)
    (hσ : σ^2 ≤ t) (hp : 0 ≤ P) (a k v : OSFourSpace)
    (hv : ‖v‖ ≤ P) (hy : ‖k+(a+v)‖^2 ≤ Q) (hg : δ^2 ≤ Q) (u : ℕ) :
    (1+P+‖k‖)^u * exp (-t*Q) ≤
      price u a*(1+P)^u * exp (-δ^2*t/2) * (σ^u)⁻¹ *
        normalPacketWeight (σ • (k+(a+v))) := by
  let x := ‖σ • (k+(a+v))‖
  have hx : 0 ≤ x := norm_nonneg _
  have he : x = σ*‖k+(a+v)‖ := by rw [show x=‖σ • (k+(a+v))‖ from rfl,norm_smul,norm_of_nonneg hs.le]
  have hx2 : x^2 ≤ t*Q := by
    rw [he,mul_pow]
    exact mul_le_mul hσ hy (sq_nonneg _) ht.le
  have hb : 1+P+‖k‖ ≤ (2+‖a‖)*(1+P)*(1+x)/σ := by
    have he' := norm_sub_le (k+(a+v)) (a+v)
    rw [add_sub_cancel_right] at he'
    have e : ‖k‖ ≤ ‖k+(a+v)‖ + (‖a‖+P) :=
      he'.trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add le_rfl hv)))
    have b : 1+P+‖k‖ ≤ (2+‖a‖)*(1+P)+‖k+(a+v)‖ := by nlinarith [norm_nonneg a]
    have ha : 1 ≤ (2+‖a‖)*(1+P) := by nlinarith [norm_nonneg a]
    rw [le_div_iff₀ hs]
    nlinarith only [he,mul_le_mul_of_nonneg_right b hs.le,
      mul_le_of_le_one_right (by positivity : 0 ≤ (2+‖a‖)*(1+P)) hs1,le_mul_of_one_le_left hx ha]
  have ht' := exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left hg ht.le] : -t*Q ≤ -δ^2*t/2 + -x^2/2)
  rw [exp_add] at ht'
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb u) ht' (exp_pos _).le (by positivity)).trans ?_
  rw [div_pow,mul_pow,mul_pow]
  let A := (2+‖a‖)^u * (1+P)^u * exp (-δ^2*t/2) * (σ^u)⁻¹
  have h := mul_le_mul_of_nonneg_left (packet_polynomial hx u) (by unfold A; positivity : 0 ≤ A)
  unfold A at h
  unfold price normalPacketWeight
  change _ ≤ _ * ((1+x)^6)⁻¹
  convert h using 1 <;> ring

end UV.MarkedRoot
