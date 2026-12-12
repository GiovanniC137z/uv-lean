import UV.SmoothReflection
import UV.RevisionGaussExchange

/-! A fibre test with no finite second-moment assumption. -/
noncomputable section
namespace UV.SlowDamping
open MeasureTheory Filter Real Set
open scoped Topology

def density (F : ℝ → ℝ) (w u p : ℝ) :=
  cos (p*u) * F (p^2) / (p^2 + w^2)

def covariance (F : ℝ → ℝ) (w u : ℝ) :=
  (∫ p, density F w u p) / (2*π)

def kernel (F : ℝ → ℝ) (w u v : ℝ) :=
  (1-cos v) / (v^2+w^2*u^2) * F (v^2/u^2)

variable {F : ℝ → ℝ} {w M : ℝ}

theorem density_bound (hw : 0 < w) (hF : ∀ x ≥ 0, |F x| ≤ M) (u p : ℝ) :
    ‖density F w u p‖ ≤ (M * (1+(w^2)⁻¹)) * (1+p^2)⁻¹ := by
  have hM := (abs_nonneg _).trans (hF (p^2) (sq_nonneg _))
  rw [density, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < p^2+w^2),
    ← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right (mul_le_mul (abs_cos_le_one _) (hF _ (sq_nonneg p))
    (abs_nonneg _) zero_le_one) (by positivity : 0 ≤ p^2+w^2)).trans
  rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [add_mul, mul_add (w^2)⁻¹, inv_mul_cancel₀ (by positivity)]
  nlinarith [show 0 ≤ (w^2)⁻¹*p^2 by positivity]

theorem density_integrable (hw : 0 < w) (hm : Measurable F) (hF : ∀ x ≥ 0, |F x| ≤ M)
    (u : ℝ) : Integrable (density F w u) :=
  (integrable_inv_one_add_sq.const_mul _).mono'
    (by unfold density; exact (show Measurable _ by fun_prop).aestronglyMeasurable) (ae_of_all _ (density_bound hw hF u))

theorem quotient (hw : 0 < w) (hm : Measurable F) (hF : ∀ x ≥ 0, |F x| ≤ M)
    {u : ℝ} (hu : 0 < u) :
    (covariance F w 0 - covariance F w u)/u =
      ∫ v, kernel F w u v / (2*π) := by
  have hs := Measure.integral_comp_mul_left (kernel F w u) u
  rw [abs_of_pos (inv_pos.mpr hu), smul_eq_mul, ← div_eq_inv_mul] at hs
  have eqn : (fun p => kernel F w u (u*p)) =
      fun p => (density F w 0 p - density F w u p) / u^2 := by
    funext p
    unfold kernel density
    rw [mul_pow, mul_div_cancel_left₀ _ (by positivity : u^2 ≠ 0), mul_zero, cos_zero,
      mul_comm u p]
    field_simp
  rw [eqn, integral_div, integral_sub (density_integrable hw hm hF 0)
    (density_integrable hw hm hF u)] at hs
  unfold covariance
  rw [integral_div, ← sub_div, div_right_comm]
  congr 1
  field_simp at hs ⊢
  exact hs

theorem kernel_bound (hw : 0 < w) (hF : ∀ x ≥ 0, |F x| ≤ M) {u : ℝ}
    (hu : 0 < u) (v : ℝ) :
    ‖kernel F w u v‖ ≤ (4*M) * (1+v^2)⁻¹ := by
  have hs := sq_le_sq.mpr (abs_sin_le_abs (x := v/2))
  have hc := cos_two_mul' (v/2)
  rw [show 2*(v/2) = v by ring] at hc
  have hb : 1-cos v ≤ v^2/2 := by nlinarith [sin_sq_add_cos_sq (v/2)]
  have hd : 0 < v^2+w^2*u^2 := by positivity
  rw [kernel, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos hd, abs_of_nonneg (sub_nonneg.mpr (cos_le_one _)), mul_right_comm,
    ← div_eq_mul_inv]
  refine mul_le_mul ?_ (hF _ (by positivity)) (abs_nonneg _) (by positivity)
  rw [div_le_div_iff₀ hd (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ 1 + cos v by linarith [neg_one_le_cos v]) (sq_nonneg v),
    show 0 ≤ w^2*u^2 by positivity]

theorem flat_slope (hw : 0 < w) (hm : Measurable F) (hF : ∀ x ≥ 0, |F x| ≤ M)
    (ht : Tendsto F atTop (𝓝 0)) :
    Tendsto (fun u => (covariance F w 0 - covariance F w u)/u) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u => ∫ v, kernel F w u v) (𝓝[>] 0) (𝓝 (∫ _v : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun _ => by unfold kernel; fun_prop) ?_
      (integrable_inv_one_add_sq.const_mul (4*M)) ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ae_of_all _ (kernel_bound hw hF hu)
    · have hv0 : ∀ᵐ v : ℝ, v ≠ 0 := by simp [ae_iff]
      filter_upwards [hv0] with v hv
      have hh : Tendsto (fun u : ℝ => v^2/u^2) (𝓝[>] 0) atTop := by
        simp only [div_eq_mul_inv, ← inv_pow]
        exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          tendsto_inv_nhdsGT_zero).const_mul_atTop (sq_pos_of_ne_zero hv)
      have hr : Tendsto (fun u => (1-cos v)/(v^2+w^2*u^2)) (𝓝[>] (0:ℝ))
          (𝓝 ((1-cos v)/(v^2+w^2*0^2))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add
          (tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))) (by simp [hv])
      simpa [kernel, Function.comp_def] using hr.mul (ht.comp hh)
  simp only [integral_zero] at h
  apply (show Tendsto (fun u => (∫ v, kernel F w u v)/(2*π)) (𝓝[>] 0) (𝓝 0) by
    simpa using h.div_const (2*π)).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [quotient hw hm hF hu, integral_div]

theorem covariance_continuous (hw : 0 < w) (hm : Measurable F) (hF : ∀ x ≥ 0, |F x| ≤ M) :
    Continuous (covariance F w) := by
  unfold covariance
  refine Continuous.div_const (continuous_of_dominated
    (fun u => (density_integrable hw hm hF u).aestronglyMeasurable)
    (fun u => ae_of_all _ (density_bound hw hF u)) (integrable_inv_one_add_sq.const_mul _) ?_) _
  exact ae_of_all _ (fun p => by unfold density; fun_prop)

theorem covariance_even (F : ℝ → ℝ) (w u : ℝ) : covariance F w (-u) = covariance F w u := by
  simp [covariance, density, mul_neg, cos_neg]

theorem covariance_peak (hw : 0 < w) (hm : Measurable F) (hF : ∀ x ≥ 0, |F x| ≤ M)
    (hn : ∀ x ≥ 0, 0 ≤ F x) (hs : 0 < volume {p : ℝ | 0 < F (p^2)})
    {u : ℝ} (hu : 0 < u) :
    0 < covariance F w 0 ∧ covariance F w u < covariance F w 0 := by
  have hp : ∃ᵐ p : ℝ, 0 < F (p^2) := frequently_ae_iff.mpr hs.ne'
  have hcos : ∀ᵐ p : ℝ, cos (p*u) < 1 := by
    apply ae_iff.mpr
    apply measure_mono_null _ ((countable_range (fun k : ℤ => (k:ℝ)*(2*π)/u)).measure_zero volume)
    intro p h
    obtain ⟨k,hk⟩ := (cos_eq_one_iff (p*u)).mp (le_antisymm (cos_le_one _) (not_lt.mp h))
    exact ⟨k, (div_eq_iff hu.ne').mpr hk⟩
  have nn : 0 ≤ density F w 0 := by
    intro p
    simp only [Pi.zero_apply, density, mul_zero, cos_zero, one_mul]
    exact div_nonneg (hn _ (sq_nonneg _)) (by positivity)
  unfold covariance
  constructor
  · apply div_pos _ (by positivity)
    refine (integral_pos_iff_support_of_nonneg nn (density_integrable hw hm hF 0)).mpr
      (pos_of_ne_zero (frequently_ae_iff.mp ?_))
    apply hp.mono
    intro p hp'
    simp only [density, mul_zero, cos_zero, one_mul]
    exact (div_pos hp' (by positivity : 0 < p^2+w^2)).ne'
  · apply div_lt_div_of_pos_right _ (by positivity)
    apply sub_pos.mp
    rw [← integral_sub (density_integrable hw hm hF 0) (density_integrable hw hm hF u)]
    have hnn : 0 ≤ fun p => density F w 0 p - density F w u p := by
      intro p
      simp only [Pi.zero_apply, density, mul_zero, cos_zero, one_mul]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (hn _ (sq_nonneg _)) (cos_le_one _)) (by positivity))
    refine (integral_pos_iff_support_of_nonneg hnn ((density_integrable hw hm hF 0).sub
      (density_integrable hw hm hF u))).mpr (pos_of_ne_zero (frequently_ae_iff.mp ?_))
    apply (hp.and_eventually hcos).mono
    rintro p ⟨hf,hc⟩
    simp only [density, mul_zero, cos_zero, one_mul]
    exact (sub_pos.mpr (div_lt_div_of_pos_right (mul_lt_of_lt_one_left hf hc)
      (by positivity : 0 < p^2+w^2))).ne'

/-- A dyadic argument using the gap directly. No logarithm or differentiability
of the covariance near the origin is required. -/
theorem dyadic_failure {K : ℝ → ℝ} (hk : 0 < K 0)
    (ht : Tendsto (fun u => (K 0-K u)/u) (𝓝[>] 0) (𝓝 0))
    {a : ℝ} (ha : 0 < a) (hka : K a < K 0) :
    ∃ n : ℕ, let u := (1/2:ℝ)^(n+1)*a
             K 0 * K (2*u) < K u ^ 2 := by
  let t (n : ℕ) := (1/2:ℝ)^n*a
  have tp (n : ℕ) : 0 < t n := by unfold t; positivity
  have tz : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall tp⟩
    simpa [t] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const a
  by_contra! h
  have lo (n : ℕ) : (K 0-K a)/a ≤ (K 0-K (t n))/t n := by
    induction n with
    | zero => simp [t]
    | succ n ih =>
      have recu : t n = 2*t (n+1) := by unfold t; rw [pow_succ]; ring
      refine ih.trans ?_
      rw [recu, div_le_div_iff₀ (by have := tp (n+1); positivity) (tp (n+1)), mul_left_comm]
      have hi : K (t (n+1)) ^ 2 ≤ K 0 * K (2*t (n+1)) := le_of_not_gt (h n)
      have hx : K 0 - K (2*t (n+1)) ≤ 2 * (K 0-K (t (n+1))) := by
        apply le_of_mul_le_mul_left _ hk
        nlinarith [sq_nonneg (K 0-K (t (n+1)))]
      nlinarith [mul_le_mul_of_nonneg_right hx (tp (n+1)).le]
  exact (not_le.mpr (div_pos (sub_pos.mpr hka) ha))
    (ge_of_tendsto (ht.comp tz) (.of_forall lo))


theorem smooth_obstruction (hw : 0 < w) (hm : Measurable F) (hF : ∀ x ≥ 0, |F x| ≤ M)
    (hn : ∀ x ≥ 0, 0 ≤ F x) (hs : 0 < volume {p : ℝ | 0 < F (p^2)})
    (ht : Tendsto F atTop (𝓝 0)) :
    ∃ f : Fin 2 → ℝ → ℝ, (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      (∀ i j, Integrable (fun z : ℝ × ℝ =>
        f i z.1 * f j z.2 * covariance F w (z.1 + z.2))) ∧
      (Matrix.of fun i j => reflectionPair (covariance F w) (f i) (f j)).det < 0 ∧
      ¬ (Matrix.of fun i j => reflectionPair (covariance F w) (f i) (f j)).PosSemidef := by
  let K := covariance F w
  have hc : Continuous K := covariance_continuous hw hm hF
  obtain ⟨hk,hka⟩ := covariance_peak hw hm hF hn hs zero_lt_one
  obtain ⟨n, hn⟩ := dyadic_failure hk (flat_slope hw hm hF ht) zero_lt_one hka
  let u := (1/2:ℝ)^(n+1)*1
  have hu : 0 < u := by unfold u; positivity
  let D (x : ℝ) := K (x+x)*K ((x+u)+(x+u)) - K (x+(x+u))*K ((x+u)+x)
  have hd : Continuous D := by unfold D; fun_prop
  have hd0 : D 0 < 0 := by
    change K 0 * K (2*u) < K u ^ 2 at hn
    simpa [D, two_mul, sq] using sub_neg.mpr hn
  have ht' : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) :=
    hd.continuousAt.continuousWithinAt
  obtain ⟨c, hc', hn'⟩ := (Eventually.and (show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin) (ht'.eventually (gt_mem_nhds hd0))).exists
  exact smooth_counterexample_of_negative_point_determinant hc (show 0 < c from hc')
    (add_pos hc' hu) hn'


end UV.SlowDamping
