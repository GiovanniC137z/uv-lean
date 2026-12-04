import UV.DetectedMarkLogarithm
import UV.DetectedMarkPositiveOrder

/-! The common depth can depend on the entire history. Absolute integrability
on history × momentum is equivalent to a moment of that same history law,
with a separate obstruction at a collapsed depth. -/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology

namespace UV.DetectedMark

private theorem envelope_nonneg (m : ℕ) (τ : ℝ) (k : ℝ × Transverse) : 0 ≤ envelope m τ k := by
  unfold envelope weight
  positivity

private theorem cost_nonneg (m : ℕ) (τ : ℝ) : 0 ≤ cost m τ :=
  integral_nonneg (envelope_nonneg m τ)

private theorem cost_measurable (m : ℕ) : Measurable (cost m) := by
  have h : Measurable (fun p : ℝ × (ℝ × Transverse) => envelope m p.1 p.2) := by
    unfold envelope weight
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Ω → ℝ}

private theorem joint_iff_cost (m : ℕ) (hτ : Measurable τ) (hp : ∀ᵐ ω ∂μ, 0 < τ ω) :
    Integrable (fun p : Ω × (ℝ × Transverse) => envelope m (τ p.1) p.2) (μ.prod volume) ↔
      Integrable (fun ω => cost m (τ ω)) μ := by
  have h : Measurable (fun p : Ω × (ℝ × Transverse) => envelope m (τ p.1) p.2) := by
    unfold envelope weight
    fun_prop
  rw [integrable_prod_iff h.aestronglyMeasurable, and_iff_right (hp.mono
    (fun _ ht => envelope_integrable m ht))]
  simp only [Real.norm_of_nonneg (envelope_nonneg _ _ _), cost]

/-- For finite depth laws supported in (0,1], the unmarked loop is jointly
integrable exactly when the logarithmic depth cost has finite expectation. -/
theorem zero_order_law_iff [IsFiniteMeasure μ] (hτ : Measurable τ) (hs : ∀ᵐ ω ∂μ, τ ω ∈ Ioc 0 1) :
    Integrable (fun p : Ω × (ℝ × Transverse) => envelope 0 (τ p.1) p.2) (μ.prod volume) ↔
      Integrable (fun ω => log (1 / τ ω)) μ := by
  rw [joint_iff_cost 0 hτ (hs.mono fun _ h => h.1)]
  let f := fun ω => cost 0 (τ ω)
  let g := fun ω => π ^ 2 * log (1 / τ ω)
  have hdiff : Integrable (f - g) μ := by
    apply (integrable_const (π ^ 2 * (π + 2 + |eulerMascheroniConstant|))).mono'
    · exact (((cost_measurable 0).comp hτ).sub
        (measurable_const.mul (Real.measurable_log.comp (measurable_const.div hτ)))).aestronglyMeasurable
    · exact hs.mono fun _ h => zero_order_error_bound h.1 h.2
  have hscale := integrable_const_mul_iff (μ := μ) (isUnit_iff_ne_zero.mpr (sq_pos_of_pos pi_pos).ne')
    (fun ω => log (1 / τ ω))
  change Integrable f μ ↔ _
  rw [← hscale]
  change Integrable f μ ↔ Integrable g μ
  exact ⟨fun hf => sub_sub_cancel f g ▸ hf.sub hdiff,
    fun hg => sub_add_cancel f g ▸ hdiff.add hg⟩

/-- For every positive integer mark order the exact joint criterion is the
inverse (m/2)-moment of the common depth. No independence of the history is used. -/
theorem positive_order_law_iff (m : ℕ) (hm : 0 < m) (hτ : Measurable τ)
    (hs : ∀ᵐ ω ∂μ, τ ω ∈ Ioc 0 1) :
    Integrable (fun p : Ω × (ℝ × Transverse) => envelope m (τ p.1) p.2) (μ.prod volume) ↔
      Integrable (fun ω => (τ ω) ^ (-((m : ℝ) / 2))) μ := by
  rw [joint_iff_cost m hτ (hs.mono fun _ h => h.1)]
  obtain ⟨c, C, hc, hbounds⟩ := positive_order_uniform m hm
  constructor
  · intro h
    apply (h.div_const c).mono' (hτ.pow_const _).aestronglyMeasurable
    filter_upwards [hs] with ω hω
    have hp := Real.rpow_pos_of_pos hω.1 ((m : ℝ) / 2)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hω.1.le _), Real.rpow_neg hω.1.le, ← one_div,
      div_le_div_iff₀ hp hc, one_mul]
    exact (hbounds _ hω.1 hω.2).1.trans_eq (mul_comm _ _)
  · intro h
    apply (h.const_mul C).mono' ((cost_measurable m).comp hτ).aestronglyMeasurable
    filter_upwards [hs] with ω hω
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (cost_nonneg _ _), Real.rpow_neg hω.1.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hω.1 _), mul_comm]
    exact (hbounds _ hω.1 hω.2).2

/-- At zero depth the original positive momentum integral diverges for every
mark order. This is stated using nonintegrability, since the real Bochner
integral alone cannot distinguish divergence from a zero value. -/
theorem collapsed_not_integrable (m : ℕ) : ¬ Integrable (envelope m 0) := by
  intro hi
  have hle {t : ℝ} (ht : 0 < t) : cost m t ≤ cost m 0 := by
    apply integral_mono (envelope_integrable m ht) hi
    intro k
    unfold envelope weight
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  by_cases hm : m = 0
  · subst m
    let A := π ^ 2 * (π + 2 + |eulerMascheroniConstant|)
    have hinf := (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).const_mul_atTop
      (sq_pos_of_pos Real.pi_pos)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨t, ht, ht1, hbig⟩ := (hpos.and
      (hsmall.and (hinf.eventually (eventually_gt_atTop (cost 0 0 + A))))).exists
    have he := (abs_le.mp (zero_order_error_bound ht ht1.le)).1
    rw [one_div, Real.log_inv] at he
    change cost 0 0 + A < π ^ 2 * -log t at hbig
    dsimp [A] at hbig
    linarith [hle ht]
  · obtain ⟨c, C, hc, hbounds⟩ := positive_order_uniform m (Nat.pos_of_ne_zero hm)
    have hp : 0 < (m : ℝ) / 2 := by exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) two_pos
    have hzero : Tendsto (fun t : ℝ => t ^ ((m : ℝ) / 2) * cost m 0) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hp.le).tendsto (0 : ℝ)).mul_const (cost m 0)
      simpa only [Real.zero_rpow hp.ne', zero_mul] using h.mono_left nhdsWithin_le_nhds
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨t, ht, ht1, hlt⟩ := (hpos.and
      (hsmall.and (hzero.eventually (gt_mem_nhds hc)))).exists
    exact (not_lt_of_ge ((hbounds t ht ht1.le).1.trans
      (mul_le_mul_of_nonneg_left (hle ht) (Real.rpow_nonneg ht.le _)))) hlt

/-- A positive-measure set of histories of depth zero obstructs joint absolute
integrability, independently of the law on the remaining histories. -/
theorem zero_atom_obstructs (m : ℕ) (hτ : Measurable τ)
    (hatom : μ {ω | τ ω = 0} ≠ 0) :
    ¬ Integrable (fun p : Ω × (ℝ × Transverse) => envelope m (τ p.1) p.2) (μ.prod volume) := by
  intro h
  have hmeas : Measurable (fun p : Ω × (ℝ × Transverse) => envelope m (τ p.1) p.2) := by
    unfold envelope weight
    fun_prop
  have hf := ((integrable_prod_iff hmeas.aestronglyMeasurable).mp h).1
  have hn : ∀ᵐ ω ∂μ, τ ω ≠ 0 := hf.mono fun ω hi he =>
    collapsed_not_integrable m (he ▸ hi)
  exact hatom (by simpa only [not_not] using ae_iff.mp hn)

end UV.DetectedMark
