import UV.ContinueWilsonChargedShared

/-! Character expansion at a common Wilson length. Zero axial frequency
gives a signed power of the length, including on a multiply marked hop. -/

noncomputable section
open Real Finset MeasureTheory Set
open scoped ContDiff
namespace UV

def wilsonHopSign (σ : Bool) : ℤ := if σ then 1 else -1

def wilsonMarkCharacter (q : ℤ) (h : ℝ) : ℂ :=
  Complex.exp (((q:ℂ)*(h:ℂ))*Complex.I)

/-- Coefficient and frequency of one of the two endpoint characters. -/
def wilsonMarkCoefficient (m : ℤ) (σ c : Bool) : ℂ :=
  if m=0 then (if c then (wilsonHopSign σ:ℂ) else 0)
  else (if c then 1 else -1)/(Complex.I*(m:ℂ))

def wilsonMarkFrequency (m : ℤ) (σ c : Bool) : ℤ := if c then wilsonHopSign σ*m else 0

theorem wilson_mark_character_add (p q : ℤ) (h : ℝ) :
    wilsonMarkCharacter (p+q) h = wilsonMarkCharacter p h * wilsonMarkCharacter q h := by
  simp [wilsonMarkCharacter,add_mul,Complex.exp_add]

theorem wilson_segment_characters (m : ℤ) (σ : Bool) (h : ℝ) :
    wilsonSegmentMark m ((wilsonHopSign σ:ℝ)*h) =
      ∑ c : Bool, wilsonMarkCoefficient m σ c * (h:ℂ)^(if m=0 then 1 else 0 : ℕ) *
        wilsonMarkCharacter (wilsonMarkFrequency m σ c) h := by
  by_cases hm : m=0
  · subst m; cases σ <;> simp [wilsonMarkCoefficient,wilsonHopSign,wilsonMarkCharacter,wilsonMarkFrequency,wilson_segment_zero]
  rw [wilson_segment_formula hm,Fintype.sum_bool]
  cases σ <;> simp [wilsonMarkCoefficient,wilsonHopSign,wilsonMarkCharacter,wilsonMarkFrequency,hm,div_eq_mul_inv] <;>
    ring_nf

theorem wilson_mark_coefficient_bound (m : ℤ) (σ c : Bool) :
    ‖wilsonMarkCoefficient m σ c‖^2 ≤ 2/(1+(m:ℝ)^2) := by
  by_cases hm : m=0
  · subst m; cases c <;> cases σ <;> norm_num [wilsonMarkCoefficient,wilsonHopSign]
  have hm1 : 1 ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have hsq : 1 ≤ (m:ℝ)^2 := by nlinarith [sq_abs (m:ℝ),sq_nonneg (|(m:ℝ)|-1)]
  have hn : ‖(m:ℂ)‖ = |(m:ℝ)| := by rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  have h : (1/|(m:ℝ)|)^2 ≤ 2/(1+(m:ℝ)^2) := by
    rw [div_pow,one_pow,sq_abs]
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    linarith
  cases c <;> simpa [wilsonMarkCoefficient,hm,norm_div,norm_mul,hn] using h

theorem wilson_mark_word {n : ℕ} (m : Fin n → ℤ) (σ : Fin n → Bool) (h : ℝ) :
    (∏ i, wilsonSegmentMark (m i) ((wilsonHopSign (σ i):ℝ)*h)) =
    ∑ c : Fin n → Bool, (∏ i, wilsonMarkCoefficient (m i) (σ i) (c i)) *
      (h:ℂ)^(∑ i, if m i=0 then 1 else 0 : ℕ) *
      wilsonMarkCharacter (∑ i, wilsonMarkFrequency (m i) (σ i) (c i)) h := by
  simp_rw [wilson_segment_characters]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply sum_congr rfl; intro c _
  rw [prod_mul_distrib,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  congr 1
  simp only [wilsonMarkCharacter,Int.cast_sum,Finset.sum_mul,Complex.exp_sum]

theorem wilson_length_marked_integral {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : Function.support u ⊆ Icc (1:ℝ) 2) {n : ℕ} (m : Fin n → ℤ) (σ : Fin n → Bool) (a b : ℕ) (q : ℤ) :
    (∫ h : ℝ, u h*(h:ℂ)^a/(h:ℂ)^b * wilsonMarkCharacter q h *
      ∏ i, wilsonSegmentMark (m i) ((wilsonHopSign (σ i):ℝ)*h)) =
    ∑ c : Fin n → Bool, (∏ i, wilsonMarkCoefficient (m i) (σ i) (c i)) *
      wilsonLengthCharacter (fun h : ℝ => u h*(h:ℂ)^(a+∑ i, if m i=0 then 1 else 0)/(h:ℂ)^b)
        (q+∑ i, wilsonMarkFrequency (m i) (σ i) (c i)) := by
  let s : ℕ := ∑ i, if m i=0 then 1 else 0
  let v := fun h : ℝ => u h*(h:ℂ)^(a+s)/(h:ℂ)^b
  let coeff := fun c : Fin n → Bool => ∏ i, wilsonMarkCoefficient (m i) (σ i) (c i)
  let freq := fun c : Fin n → Bool => ∑ i, wilsonMarkFrequency (m i) (σ i) (c i)
  have hi : Integrable v := by
    obtain ⟨hc,hd⟩ := wilson_length_window hu hs (a+s) b
    exact hd.continuous.integrable_of_hasCompactSupport hc
  have wh (c : Fin n → Bool) : Integrable (fun h => coeff c * (wilsonMarkCharacter (q+freq c) h*v h)) := by
    apply Integrable.const_mul
    apply hi.bdd_mul (by apply Continuous.aestronglyMeasurable; unfold wilsonMarkCharacter; fun_prop)
    refine ⟨1,fun h => ?_⟩
    simpa only [wilsonMarkCharacter,Complex.ofReal_mul,Complex.ofReal_intCast] using
      (Complex.norm_exp_ofReal_mul_I ((q+freq c:ℤ)*h)).le
  calc
    _ = ∫ h : ℝ, ∑ c : Fin n → Bool, coeff c * (wilsonMarkCharacter (q+freq c) h*v h) := by
      apply integral_congr_ae (ae_of_all _ fun h => ?_)
      rw [wilson_mark_word,mul_sum]
      apply sum_congr rfl; intro c _
      rw [wilson_mark_character_add]
      dsimp only [s,v,coeff,freq]
      rw [pow_add]
      ring
    _ = _ := by
      rw [integral_finset_sum _ (fun c _ => wh c)]
      apply sum_congr rfl; intro c _
      rw [integral_const_mul]
      congr 1
      unfold wilsonLengthCharacter wilsonMarkCharacter
      dsimp only [v,s,freq]
      push_cast
      rfl

end UV
