import UV.SchwingerTauEnvelope
import UV.Gap

/-! Actual integration of the source tau envelope under independent line
measures. The zero atom condition is used separately from inverse moments. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal BigOperators

namespace UV

theorem inversePower_integrable_of_inverseMoment (ρ : Measure ℝ)
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {r : ℝ}
    (hM : inverseMoment ρ r < ⊤) : Integrable (fun τ : ℝ => τ ^ (-r)) ρ := by
  have hp := ae_positive_of_support_no_atom ρ hneg hzero
  have hrho : ρ.restrict (Ioi 0) = ρ := Measure.restrict_eq_self_of_ae_mem hp
  have hnonneg : ∀ᵐ τ ∂ρ, 0 ≤ τ ^ (-r) := hp.mono fun _ hτ => Real.rpow_nonneg hτ.le _
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
  simpa only [inverseMoment, hrho] using hM

theorem inversePower_integral_eq_inverseMoment (ρ : Measure ℝ)
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) (r : ℝ) :
    (∫ τ : ℝ, τ ^ (-r) ∂ρ) = (inverseMoment ρ r).toReal := by
  have hp := ae_positive_of_support_no_atom ρ hneg hzero
  have hrho : ρ.restrict (Ioi 0) = ρ := Measure.restrict_eq_self_of_ae_mem hp
  rw [integral_eq_lintegral_of_nonneg_ae
    (hp.mono fun _ hτ => Real.rpow_nonneg hτ.le _) (by fun_prop)]
  simp only [inverseMoment, hrho]

theorem one_add_inversePower_integrable (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {r : ℝ}
    (hM : inverseMoment ρ r < ⊤) : Integrable (fun τ : ℝ => 1 + τ ^ (-r)) ρ :=
  (integrable_const 1).add (inversePower_integrable_of_inverseMoment ρ hneg hzero hM)

theorem one_add_inversePower_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {r : ℝ}
    (hM : inverseMoment ρ r < ⊤) :
    (∫ τ : ℝ, 1 + τ ^ (-r) ∂ρ) = (ρ Set.univ).toReal + (inverseMoment ρ r).toReal := by
  rw [integral_add (integrable_const 1) (inversePower_integrable_of_inverseMoment ρ hneg hzero hM),
    inversePower_integral_eq_inverseMoment ρ hneg hzero]
  simp [measureReal_def]

/-- The exact source sum is an independent-product sum, with precisely
one higher inverse-moment factor in each nonconstant summand. -/
theorem selectedTauEnvelope_product_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → ℝ) (r : ℝ) :
    selectedTauEnvelope τ r = (∏ i, (1 + (τ i) ^ (-1 : ℝ))) +
      ∑ j, ∏ i, (1 + (τ i) ^ (-(if i = j then 1 + r else 1))) := by
  unfold selectedTauEnvelope
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => 1 + (τ i) ^ (-(if i = j then 1 + r else 1))) (Finset.mem_univ j)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [if_neg (Finset.ne_of_mem_erase hi)]

/-- The actual endpoint moment suffices for the full printed tau envelope.
This is the final absolute-integrability step of the weighted Gaussian route. -/
theorem selectedTauEnvelope_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ρ i)]
    (hneg : ∀ i, ρ i (Iio 0) = 0) (hzero : ∀ i, ρ i {0} = 0)
    {r : ℝ} (hr : 0 ≤ r) (hM : ∀ i, inverseMoment (ρ i) (1 + r) < ⊤) :
    Integrable (fun τ : ι → ℝ => selectedTauEnvelope τ r) (Measure.pi ρ) := by
  have hlow (i : ι) : inverseMoment (ρ i) 1 < ⊤ :=
    inverseMoment_lower_order_finite (ρ i) (by norm_num) (by linarith) (hM i)
  have h0 := Integrable.fintype_prod fun i =>
    one_add_inversePower_integrable (ρ i) (hneg i) (hzero i) (hlow i)
  have hj (j : ι) := Integrable.fintype_prod fun i =>
    one_add_inversePower_integrable (ρ i) (hneg i) (hzero i)
      (show inverseMoment (ρ i) (if i = j then 1 + r else 1) < ⊤ by
        split_ifs <;> first | exact hM i | exact hlow i)
  apply (h0.add (integrable_finset_sum _ fun j _ => hj j)).congr
  filter_upwards with τ
  exact (selectedTauEnvelope_product_expansion τ r).symm

/-- The alternative positive-gap hypothesis gives the same actual
finite tau integral, for arbitrary nonnegative real numerator order. -/
theorem selectedTauEnvelope_integrable_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ρ i)]
    (τstar : ι → ℝ) (hτstar : ∀ i, 0 < τstar i)
    (hgap : ∀ i, ∀ᵐ τ ∂ρ i, τstar i ≤ τ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun τ : ι → ℝ => selectedTauEnvelope τ r) (Measure.pi ρ) := by
  have hs (i : ι) := positive_gap_support_no_atom (ρ i) (hτstar i) (hgap i)
  exact selectedTauEnvelope_integrable ρ (fun i => (hs i).1) (fun i => (hs i).2) hr
    (fun i => positive_gap_inverseMoment_finite (ρ i) (hτstar i) (hgap i) (by linarith))

end UV
