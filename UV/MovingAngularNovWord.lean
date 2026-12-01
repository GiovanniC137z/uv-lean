import UV.MovingSeamTrace

/-! The angular Feynman--Kac weight of a complete chronological heat-hop word.
The hop times may depend on the same tuple of seam parameters. -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped BigOperators
namespace UV.MovingChargedDepth

/-- Accumulated angular Fourier shift. A creation has sign +1 and its adjoint
has sign -1. Simultaneous marks use the manuscript's closed inequality. -/
def angularWordShift {ι P : Type*} [Fintype ι]
    (sign : ι → ℤ) (τ : ι → P → ℝ) (y : P) (t : ℝ) : ℤ :=
  ∑ i, if τ i y ≤ t then sign i else 0

/-- Relative angular potential along the chosen radial path. -/
def angularWordCost {ι P : Type*} [Fintype ι] (j₀ δ : ℝ) (ℓ : ℤ)
    (sign : ι → ℤ) (τ : ι → P → ℝ) (X : ℝ → ℝ) (y : P) (t : ℝ) : ℝ :=
  ((j₀ + ℓ * (angularWordShift sign τ y t : ℝ)) ^ 2 - δ ^ 2) * (X t ^ 8)⁻¹

def angularWordWeight {ι P : Type*} [Fintype ι] (j₀ δ T : ℝ) (ℓ : ℤ)
    (sign : ι → ℤ) (τ : ι → P → ℝ) (X : ℝ → ℝ) (y : P) : ℝ :=
  exp (-∫ t in Ioc 0 T, angularWordCost j₀ δ ℓ sign τ X y t)

private theorem wordShift_measurable {ι P : Type*} [Fintype ι] [MeasurableSpace P]
    (sign : ι → ℤ) {τ : ι → P → ℝ} (hτ : ∀ i, Measurable (τ i)) :
    Measurable (fun z : P × ℝ => angularWordShift sign τ z.1 z.2) := by
  unfold angularWordShift
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_le ((hτ i).comp measurable_fst) measurable_snd)
      measurable_const measurable_const

private theorem wordCost_measurable {ι P : Type*} [Fintype ι] [MeasurableSpace P]
    (j₀ δ : ℝ) (ℓ : ℤ) (sign : ι → ℤ) {τ : ι → P → ℝ} (hτ : ∀ i, Measurable (τ i))
    {X : ℝ → ℝ} (hX : Measurable X) :
    Measurable (fun z : P × ℝ => angularWordCost j₀ δ ℓ sign τ X z.1 z.2) := by
  have hs : Measurable (fun z : P × ℝ => (angularWordShift sign τ z.1 z.2 : ℝ)) :=
    (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp (wordShift_measurable sign hτ)
  exact ((((hs.const_mul (ℓ : ℝ)).const_add j₀).pow_const 2).sub_const (δ^2)).mul
    (((hX.comp measurable_snd).pow_const 8).inv)

/-- A common positive gap on the Fourier orbit controls every chronological
history, including overlapping loops parameterized jointly by a single y.
A positive lower bound on the path on the slab gives genuine integrability
of its accumulated relative potential. -/
theorem angular_word_weight {ι P : Type*} [Fintype ι] [MeasurableSpace P]
    (j₀ : ℝ) {δ T ρ : ℝ} (ℓ : ℤ) (sign : ι → ℤ) {τ : ι → P → ℝ}
    (hτ : ∀ i, Measurable (τ i)) {X : ℝ → ℝ} (hX : Measurable X)
    (hρ : 0 < ρ) (hmin : ∀ t ∈ Ioc 0 T, ρ ≤ X t)
    (hδ : 0 < δ) (hgap : ∀ n : ℤ, δ ≤ |j₀ + ℓ * (n : ℝ)|) :
    Measurable (angularWordWeight j₀ δ T ℓ sign τ X) ∧ ∀ y,
      IntegrableOn (angularWordCost j₀ δ ℓ sign τ X y) (Ioc 0 T) ∧
      0 < angularWordWeight j₀ δ T ℓ sign τ X y ∧
      angularWordWeight j₀ δ T ℓ sign τ X y ≤ 1 := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hm := wordCost_measurable j₀ δ ℓ sign hτ hX
  refine ⟨continuous_exp.measurable.comp (hm.stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable.neg, ?_⟩
  intro y
  let B := |j₀| + |(ℓ : ℝ)| * ∑ i, |(sign i : ℝ)|
  have bound (t : ℝ) : |j₀ + (ℓ : ℝ) * (angularWordShift sign τ y t : ℝ)| ≤ B := by
    refine (abs_add_le ..).trans (add_le_add_left ?_ _)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simp only [angularWordShift, Int.cast_sum, apply_ite (fun n : ℤ => (n : ℝ)), Int.cast_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs <;> simp
  have hn (t : ℝ) : 0 ≤ (j₀ + (ℓ : ℝ) * (angularWordShift sign τ y t : ℝ))^2-δ^2 := by
    nlinarith [sq_abs (j₀ + (ℓ : ℝ) * (angularWordShift sign τ y t : ℝ)),
      sq_le_sq' (by linarith [hgap (angularWordShift sign τ y t)]) (hgap (angularWordShift sign τ y t))]
  have cp (t : ℝ) : 0 ≤ angularWordCost j₀ δ ℓ sign τ X y t :=
    mul_nonneg (hn t) (inv_nonneg.mpr (by positivity))
  refine ⟨Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (B^2 * (ρ^8)⁻¹) ?_, exp_pos _, exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg cp))⟩
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (cp t)]
  apply mul_le_mul _ _ (inv_nonneg.mpr (by positivity)) (sq_nonneg B)
  · have hb := bound t
    have := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
    nlinarith [sq_nonneg δ]
  · exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le (hmin t ht) _)

/-- In a conserved sector |j|≥1 the j=1 reference gives the uniform
exponential suppression appearing in the BFV boundary-state argument. -/
theorem conserved_angular_weight {j T ρ : ℝ} (hT : 0≤T) (hj : 1≤|j|)
    {X : ℝ → ℝ} (hX : Measurable X) (hρ : 0<ρ) (hmin : ∀ t ∈ Ioc 0 T, ρ≤X t)
    (hmax : ∀ t ∈ Ioc 0 T, X t≤1) :
    IntegrableOn (fun t => (X t^8)⁻¹) (Ioc 0 T) ∧
    exp (-(j^2-1)*(∫ t in Ioc 0 T, (X t^8)⁻¹)) ≤ exp (-(j^2-1)*T) := by
  let μ := volume.restrict (Ioc (0:ℝ) T)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hi : Integrable (fun t => (X t^8)⁻¹) μ := by
    apply Integrable.of_bound (hX.pow_const 8).inv.aestronglyMeasurable ((ρ^8)⁻¹)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_anti₀ (pow_pos hρ _) (pow_le_pow_left₀ hρ.le (hmin t ht) _)
  have hle : T ≤ ∫ t, (X t^8)⁻¹ ∂μ := by
    have hh : (∫ _ : ℝ, (1:ℝ) ∂μ) ≤ ∫ t, (X t^8)⁻¹ ∂μ := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
      exact (one_le_inv₀ (pow_pos (hρ.trans_le (hmin t ht)) _)).mpr
        (pow_le_one₀ (hρ.le.trans (hmin t ht)) (hmax t ht))
    simpa [μ,Real.volume_Ioc,Measure.real,ENNReal.toReal_ofReal hT] using hh
  have hcoef : 0 ≤ j^2-1 := by nlinarith only [sq_abs j,one_le_pow₀ hj (n := 2)]
  exact ⟨hi,exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hcoef))⟩

end UV.MovingChargedDepth
