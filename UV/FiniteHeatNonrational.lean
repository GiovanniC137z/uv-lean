import UV.KernelSupportOperations
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Polynomial

/-! A normalized finite positive mixture of strictly positive heat depths
is not any complex rational function. The proof establishes decay against
every complex polynomial and excludes equality even on an eventual real
ray. This does not deny the existence of finite-order rational approximations. -/

noncomputable section
open Complex Polynomial Filter MeasureTheory
open scoped Topology BigOperators NNReal ENNReal

namespace UV

theorem complex_polynomial_heat_decay (P : Polynomial ℂ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun x : ℝ => P.eval (x : ℂ) * Complex.exp (-(τ : ℂ) * (x : ℂ)))
      atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add, add_mul, zero_add] using hP.add hQ
  | monomial n a =>
    have hr : Tendsto (fun x : ℝ => x ^ n * Real.exp (-τ * x)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) τ hτ
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
    simpa only [Function.comp_def, Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, mul_assoc]
      using hc.const_mul a

theorem complex_polynomial_zero_of_real_ray_decay (P : Polynomial ℂ)
    (hP : Tendsto (fun x : ℝ => P.eval (x : ℂ)) atTop (𝓝 0)) : P = 0 := by
  by_cases hd : 0 < P.degree
  · have hz : Tendsto (fun x : ℝ => ‖(x : ℂ)‖) atTop atTop := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    have hnorm := P.tendsto_norm_atTop hd hz
    exact (not_tendsto_nhds_of_tendsto_atTop hnorm 0 (by simpa using hP.norm)).elim
  · have he : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hc : Tendsto (fun _ : ℝ => P.coeff 0) atTop (𝓝 0) := by
      rw [he] at hP
      simpa only [Polynomial.eval_C] using hP
    have hc0 : P.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hc
    rw [he, hc0, Polynomial.C_0]

theorem complex_polynomial_real_ray_eventually_nonzero (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∀ᶠ x : ℝ in atTop, P.eval (x : ℂ) ≠ 0 := by
  by_cases hd : 0 < P.degree
  · have hz : Tendsto (fun x : ℝ => ‖(x : ℂ)‖) atTop atTop := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
    filter_upwards [(P.tendsto_norm_atTop hd hz).eventually_gt_atTop 0] with x hx
    exact norm_pos_iff.mp hx
  · have he : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hc : P.coeff 0 ≠ 0 := by
      intro hc
      apply hP
      rw [he, hc, Polynomial.C_0]
    apply Eventually.of_forall
    intro x
    rw [he, Polynomial.eval_C]
    exact hc

variable {ι : Type*} [Fintype ι]

theorem finiteHeatMeasure_cutoff_zero_iff (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hw : ∀ i, 0 < w i) (δ : ℝ) :
    finiteHeatMeasure w τ (Set.Iio δ) = 0 ↔ ∀ i, δ ≤ τ i := by
  classical
  constructor
  · intro hμ i
    by_contra hδ
    have hi : τ i ∈ Set.Iio δ := lt_of_not_ge hδ
    have hle : (w i : ℝ≥0∞) * (Set.Iio δ).indicator 1 (τ i) ≤
        finiteHeatMeasure w τ (Set.Iio δ) := by
      rw [finiteHeatMeasure_apply w τ measurableSet_Iio]
      exact Finset.single_le_sum
        (f := fun j => (w j : ℝ≥0∞) * (Set.Iio δ).indicator 1 (τ j))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    have hle0 : (w i : ℝ≥0∞) ≤ 0 := by
      simpa only [Set.indicator_of_mem hi, Pi.one_apply, mul_one, hμ] using hle
    exact (not_le_of_gt (ENNReal.coe_pos.mpr (hw i))) hle0
  · exact fun h => finiteHeatMeasure_gap w τ h

/-- Strict positivity of every source weight makes the minimum depth
the exact support threshold, including the endpoint convention. -/
theorem finiteHeatMeasure_minimum_gap_exact (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hnorm : ∑ i, w i = 1) (hτ : ∀ i, 0 < τ i) :
    ∃ i : ι, 0 < τ i ∧ (∀ j, τ i ≤ τ j) ∧
      ∀ δ : ℝ, finiteHeatMeasure w τ (Set.Iio δ) = 0 ↔ δ ≤ τ i := by
  classical
  haveI : Nonempty ι := by
    by_contra h
    haveI : IsEmpty ι := not_nonempty_iff.mp h
    simp at hnorm
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨i, hτ i, fun j => hi j (Finset.mem_univ j), ?_⟩
  intro δ
  rw [finiteHeatMeasure_cutoff_zero_iff w τ hw]
  constructor
  · exact fun h => h i
  · exact fun h j => h.trans (hi j (Finset.mem_univ j))

def finitePositiveHeatProfile (w : ι → ℝ≥0) (τ : ι → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * Complex.exp (-(τ i : ℂ) * z)

theorem finitePositiveHeatProfile_eq_integral (w : ι → ℝ≥0) (τ : ι → ℝ) (z : ℂ) :
    finitePositiveHeatProfile w τ z =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) * z) ∂finiteHeatMeasure w τ :=
  (finiteHeatMeasure_complex_laplace w τ z).symm

theorem finitePositiveHeatProfile_ofReal (w : ι → ℝ≥0) (τ : ι → ℝ) (x : ℝ) :
    finitePositiveHeatProfile w τ (x : ℂ) =
      ((∑ i, (w i : ℝ) * Real.exp (-τ i * x) : ℝ) : ℂ) := by
  simp only [finitePositiveHeatProfile, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg]

theorem finitePositiveHeatProfile_real_pos (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hw : ∑ i, w i = 1) (x : ℝ) :
    0 < ∑ i, (w i : ℝ) * Real.exp (-τ i * x) := by
  have hs : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw
  have hex : ∃ i, 0 < (w i : ℝ) := by
    by_contra! h
    have hz : ∑ i, (w i : ℝ) = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (w i).coe_nonneg)
    linarith
  obtain ⟨i, hi⟩ := hex
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (w j).coe_nonneg (Real.exp_nonneg _)
  · exact ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩

theorem finitePositiveHeatProfile_real_ne_zero (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hw : ∑ i, w i = 1) (x : ℝ) : finitePositiveHeatProfile w τ (x : ℂ) ≠ 0 := by
  rw [finitePositiveHeatProfile_ofReal]
  exact Complex.ofReal_ne_zero.mpr (finitePositiveHeatProfile_real_pos w τ hw x).ne'

theorem finitePositiveHeatProfile_polynomial_decay (w : ι → ℝ≥0) (τ : ι → ℝ)
    (hτ : ∀ i, 0 < τ i) (P : Polynomial ℂ) :
    Tendsto (fun x : ℝ => P.eval (x : ℂ) * finitePositiveHeatProfile w τ (x : ℂ))
      atTop (𝓝 0) := by
  classical
  have h : Tendsto (fun x : ℝ =>
      ∑ i, (w i : ℂ) * (P.eval (x : ℂ) * Complex.exp (-(τ i : ℂ) * (x : ℂ))))
      atTop (𝓝 (∑ _i : ι, (0 : ℂ))) := by
    apply tendsto_finset_sum
    intro i _
    simpa only [mul_zero] using (complex_polynomial_heat_decay P (hτ i)).const_mul (w i : ℂ)
  convert h using 1
  · funext x
    simp only [finitePositiveHeatProfile, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp

/-- Even equality on the far positive real ray is impossible after
cross-multiplying by a nonzero complex polynomial denominator. -/
theorem finitePositiveHeatProfile_not_eventually_rational
    (w : ι → ℝ≥0) (τ : ι → ℝ) (hw : ∑ i, w i = 1) (hτ : ∀ i, 0 < τ i)
    (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    ¬ (∀ᶠ x : ℝ in atTop,
      P.eval (x : ℂ) = Q.eval (x : ℂ) * finitePositiveHeatProfile w τ (x : ℂ)) := by
  intro he
  have hP0 : P = 0 := complex_polynomial_zero_of_real_ray_decay P
    ((finitePositiveHeatProfile_polynomial_decay w τ hτ Q).congr'
      (he.mono fun _ h => h.symm))
  have hQzero : ∀ᶠ x : ℝ in atTop, Q.eval (x : ℂ) = 0 := by
    filter_upwards [he] with x hx
    have hm : Q.eval (x : ℂ) * finitePositiveHeatProfile w τ (x : ℂ) = 0 := by
      simpa only [hP0, Polynomial.eval_zero] using hx.symm
    exact (mul_eq_zero.mp hm).resolve_right (finitePositiveHeatProfile_real_ne_zero w τ hw x)
  apply hQ
  apply complex_polynomial_zero_of_real_ray_decay
  exact tendsto_const_nhds.congr' (hQzero.mono fun _ h => h.symm)

/-- The mixture cannot equal any complex rational function on its
domain of definition, irrespective of numerator and denominator degrees. -/
theorem finitePositiveHeatProfile_not_complex_rational
    (w : ι → ℝ≥0) (τ : ι → ℝ) (hw : ∑ i, w i = 1) (hτ : ∀ i, 0 < τ i) :
    ¬ ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      ∀ z : ℂ, Q.eval z ≠ 0 →
        finitePositiveHeatProfile w τ z = P.eval z / Q.eval z := by
  rintro ⟨P, Q, hQ, he⟩
  apply finitePositiveHeatProfile_not_eventually_rational w τ hw hτ P Q hQ
  filter_upwards [complex_polynomial_real_ray_eventually_nonzero Q hQ] with x hx
  have h := (eq_div_iff hx).mp (he (x : ℂ) hx)
  simpa only [mul_comm] using h.symm

theorem finiteHeatMeasure_complex_laplace_not_rational
    (w : ι → ℝ≥0) (τ : ι → ℝ) (hw : ∑ i, w i = 1) (hτ : ∀ i, 0 < τ i) :
    ¬ ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      ∀ z : ℂ, Q.eval z ≠ 0 →
        (∫ t : ℝ, Complex.exp (-(t : ℂ) * z) ∂finiteHeatMeasure w τ) =
          P.eval z / Q.eval z := by
  simpa only [← finitePositiveHeatProfile_eq_integral] using
    finitePositiveHeatProfile_not_complex_rational w τ hw hτ

end UV
