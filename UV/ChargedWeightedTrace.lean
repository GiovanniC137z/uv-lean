import UV.ChargedRadialHeat

/-! Determinant-weighted trace estimates on the constructed singular
spectrum without a separate ordering or counting hypothesis. -/

noncomputable section
open MeasureTheory Set Filter Real UV.CollarEigenmode UV.ResumeCollarSpectral
open scoped Topology
namespace UV.ChargedBridge

def weightedMode {J : AngularCharge} (b : ChargedBasis J) (F : ℝ → ℝ) (i : b.index) :=
  ∫ r in Ioc (0:ℝ) 1, F r*(b.u i r)^2

theorem charged_weighted_trace (J : AngularCharge) (b : ChargedBasis J) {a : ℝ}
    (ha : 0 < a) (F : ℝ → ℝ) (hm : Measurable F) (hF : ∀ r, 0 ≤ F r)
    (hub : ∀ r ∈ Ioc 0 1, F r ≤ exp (logWeight a r)) :
    (∀ i, IntegrableOn (fun r => F r*(b.u i r)^2) (Ioc 0 1)) ∧
    (∀ t : ℝ, 0 < t → Summable (fun i => exp (-2*t*b.energy i)*weightedMode b F i)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      log (∑' i, exp (-2*t*b.energy i)*weightedMode b F i) ≤ C*collarScale t := by
  obtain ⟨B,hB,h⟩ := weighted_mode_spectral_bound (j := ((J:ℤ):ℝ)) (by exact_mod_cast J.property) ha
  have hE (i : b.index) : 1 ≤ b.energy i := by
    linarith only [(b.classicalMode i).energy_floor,sq_nonneg ((J:ℤ):ℝ)]
  have hb (i : b.index) := h (b.energy i) (zero_le_one.trans (hE i)) (b.u i) (b.g i)
    (b.classicalMode i).cont (b.classicalMode i).zero (b.classicalMode i).first
    (b.classicalMode i).second (b.classicalMode i).normalized F hm hF hub
  obtain ⟨D,hD,hd⟩ := heat_envelope_quantitative hB
  let K := fun s : ℝ => 12*B*exp (D*collarScale s+2*s)/s^3
  have hbudget (s t : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) (hst : s ≤ t) (i) :
      exp (-2*t*b.energy i)*weightedMode b F i ≤ K s*(b.energy i)⁻¹^2 := by
    have he := hd s (2*t) hs hs₁ (by linarith) _ (hE i)
    simpa only [neg_mul] using
      (mul_le_mul_of_nonneg_left (hb i).2 (exp_pos (-(2*t)*b.energy i)).le).trans he
  have hn t i : 0 ≤ exp (-2*t*b.energy i)*weightedMode b F i :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun r => mul_nonneg (hF r) (sq_nonneg _))
  have hs (t : ℝ) (ht : 0 < t) := Summable.of_nonneg_of_le (hn t)
    (hbudget (min t 1) t (lt_min ht zero_lt_one) (min_le_right ..) (min_le_left ..))
    ((basis_square_trace J b).1.mul_left (K (min t 1)))
  let S := 1 + ∑' i, (b.energy i)⁻¹^2
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨fun i => (hb i).1,hs,|log (12*B*S)| + D+5,by positivity,?_⟩
  intro t ht ht₁
  let W := ∑' i, exp (-2*t*b.energy i)*weightedMode b F i
  have hw : 0 ≤ W := tsum_nonneg (hn t)
  have hscale := collarScale_one_le ht ht₁
  have hlog := duration_neg_log_le_scale ht ht₁
  have hKs : 0 < K t := by dsimp [K]; positivity
  have hsum : W ≤ K t*S := by
    apply ((hs t ht).tsum_le_tsum (hbudget t t ht ht₁ le_rfl) ((basis_square_trace J b).1.mul_left (K t))).trans
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ hKs.le
    dsimp [S]; linarith
  change log W ≤ _
  rcases hw.eq_or_lt with hz|hp
  · rw [←hz,log_zero]
    positivity
  have h := log_le_log hp hsum
  have he : log (K t*S) = log (12*B*S) + D*collarScale t+2*t-3*log t := by
    have hx : K t*S = (12*B*S)*exp (D*collarScale t+2*t)/t^3 := by dsimp [K]; ring
    rw [hx,log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),log_exp,log_pow]
    ring
  rw [he] at h
  nlinarith only [h,hlog,hscale,ht₁,le_abs_self (log (12*B*S)),
    mul_le_mul_of_nonneg_left hscale (abs_nonneg (log (12*B*S)))]

end UV.ChargedBridge
