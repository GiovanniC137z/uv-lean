import UV.ShellHeatTail

noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {T δ : ℝ} (K : Neumann n) {x y : V n}

theorem weighted_step (hx : x ∈ B n) (hy : y ∈ B n) (ht : 0 < T) {D : ℝ} (hd : 0 < D)
    (hb : ∀ a ∈ B n, ∀ b ∈ B n, K.p T a b ≤ D) :
    K.p (T+T) x y * exp (‖x-y‖^2/(32*T)) ≤ D * (2*(2:ℝ)^(N n)) := by
  have hc (v : V n) : Continuous (K.p T v) :=
    (K.spatial ht).comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun z => K.p T z y) :=
    (K.spatial ht).comp (continuous_id.prodMk continuous_const)
  rw [K.semigroup T ht T ht x hx y hy,← integral_mul_const]
  have hi := tail_int K ht x
  have hj := tail_int K ht y
  calc
    _ ≤ ∫ z, D * (tailRow K T x z + tailRow K T y z) ∂μ n := by
      refine integral_mono_ae ((int ((hc x).mul hr)).mul_const _) ((hi.add hj).const_mul _) ?_
      filter_upwards [aeB n] with z hz
      simp only [tailRow,K.sym T ht z hz y hy]
      have h0 := K.pos T ht x z
      have h1 := K.pos T ht y z
      have htr : ‖x-y‖ ≤ ‖z-x‖+‖z-y‖ := by
        rw [norm_sub_rev z x]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hs (s : ℝ) (hs : ‖x-y‖ ≤ s+s) (hs' : 0 ≤ s) :
          exp (‖x-y‖^2/(32*T)) ≤ exp (s^2/(8*T)) := by
        apply exp_le_exp.mpr
        field_simp
        nlinarith [norm_nonneg (x-y)]
      rcases le_total ‖z-x‖ ‖z-y‖ with h|h
      · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (mul_nonneg h0 (exp_pos _).le)) hd.le)
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hb x hx z hz) h1)
          (hs _ (by linarith) (norm_nonneg (z-y))) (exp_pos _).le (by positivity)
      · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg h1 (exp_pos _).le)) hd.le)
        rw [← mul_assoc,mul_comm (K.p T x z) (K.p T y z)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hb y hy z hz) h0)
          (hs _ (by linarith) (norm_nonneg (z-x))) (exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hj,two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (K.exp_moment hx ht) (K.exp_moment hy ht)) hd.le

theorem Neumann.gaussian_upper (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x ∈ B n, ∀ y ∈ B n,
      K.p t x y ≤ C*(t^(-N n)*exp (-(‖x-y‖^2)/(16*t))) := by
  obtain ⟨D,hD,b⟩ := K.shift_bound hn
  refine ⟨D*(1/4:ℝ)^(-N n)*(2*(2:ℝ)^(N n)),by positivity,?_⟩
  intro t ht x hx y hy
  have h := ht.1
  have hb (a) (ha : a ∈ B n) (c) (hc : c ∈ B n) :
      K.p (t/2) a c ≤ D*(t/4)^(-N n) := by
    have hh := b (t/4) ⟨by positivity,by linarith [ht.2]⟩ (t/4) (by positivity) a ha c hc
    rwa [show t/4+t/4=t/2 by ring] at hh
  have hs := weighted_step K hx hy (half_pos h) (by positivity) hb
  rw [add_halves,show 32*(t/2) = 16*t by ring,div_eq_mul_one_div t 4,
    mul_rpow h.le (by norm_num : (0:ℝ) ≤ 1/4)] at hs
  rw [neg_div,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact hs.trans_eq (by ring)

end UV.ShellHeat
