import UV.WardWeightedTranslation
import UV.WardLocalIntegrability
import UV.CanonicalWardContraction

/-! The original common-cutoff Ward remainder, including the canonical
massless free expressions and arbitrary real depth. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped BigOperators Matrix Topology Matrix.Norms.Elementwise

namespace UV

theorem laplace_bare_ward_remainder_integrable_nonnegative_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ 1) m Q μ ν))
    (ν : Fin 4) : Integrable (bareWardRemainder (wardLaplaceKernel ρ 1) m Q ν) := by
  let J := bareWardRemainder (wardLaplaceKernel ρ 1) m Q ν
  have hJ : Measurable J := bareWardRemainder_measurable (wardLaplaceKernel_continuous ρ hp 1).measurable m Q ν
  have hsum : Integrable (fun k : DiracMomentum => ∑ μ,
      bareWardTensor (wardLaplaceKernel ρ 1) m Q μ μ k) :=
    integrable_finset_sum _ (fun μ _ => hH μ μ)
  have hmajor : Integrable (fun k : DiracMomentum => (4 * ‖Q‖) *
      ‖∑ μ, bareWardTensor (wardLaplaceKernel ρ 1) m Q μ μ ((1 / 8 : ℝ) • k)‖) :=
    (hsum.comp_smul (by norm_num : (1 / 8 : ℝ) ≠ 0)).norm.const_mul _
  let K : ℝ := 16 * ‖Q‖ + 8 * m + 1
  have hlocal : IntegrableOn J (closedBall (0 : DiracMomentum) K) :=
    bareWardRemainder_integrableOn_closedBall (wardLaplaceKernel_continuous ρ hp 1).measurable
      (fun u => wardLaplaceKernel_mass_bounds ρ hp 1 u) m Q ν K
  have htail : IntegrableOn J (closedBall (0 : DiracMomentum) K)ᶜ := by
    apply hmajor.integrableOn.mono' hJ.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with k hk
    have hknorm : K < ‖k‖ := by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hk
    have hkpos : 0 < ‖k‖ := by dsimp [K] at hknorm; nlinarith [norm_nonneg Q]
    have hQk : 16 * ‖Q‖ ≤ ‖k‖ := by dsimp [K] at hknorm; linarith
    have hmk : 8 * m ≤ ‖k‖ := by dsimp [K] at hknorm; nlinarith [norm_nonneg Q]
    have hsmall := laplace_bare_ward_remainder_tail ρ hp m Q k ν hkpos (by linarith [norm_nonneg Q])
    have hlarge := mul_le_mul_of_nonneg_left
      (laplace_bare_ward_scaled_tensor_lower ρ hp hm Q k hkpos hQk hmk)
      (by positivity : 0 ≤ 4 * ‖Q‖)
    apply hsmall.trans
    convert hlarge using 1
    ring
  have hall := hlocal.union htail
  simpa only [union_compl_self, integrableOn_univ] using hall

theorem laplace_bare_ward_weighted_cutoff_integrable_nonnegative_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ 1) m Q μ ν))
    (ν : Fin 4) : Integrable (fun k =>
      ‖bareWardCutoffTerm (wardLaplaceKernel ρ 1) m Q ν k‖ / (1 + ‖k‖)) := by
  let W : DiracMomentum → ℝ := fun k =>
    ‖bareWardCutoffTerm (wardLaplaceKernel ρ 1) m Q ν k‖ / (1 + ‖k‖)
  have hW : Measurable W := by
    apply (bareWardCutoffTerm_measurable (wardLaplaceKernel_continuous ρ hp 1).measurable m Q ν).norm.div
    fun_prop
  have hsum : Integrable (fun k : DiracMomentum => ∑ μ,
      bareWardTensor (wardLaplaceKernel ρ 1) m Q μ μ k) :=
    integrable_finset_sum _ (fun μ _ => hH μ μ)
  have hmajor : Integrable (fun k : DiracMomentum => (1 / 8 : ℝ) *
      ‖∑ μ, bareWardTensor (wardLaplaceKernel ρ 1) m Q μ μ ((1 / 8 : ℝ) • k)‖) :=
    (hsum.comp_smul (by norm_num : (1 / 8 : ℝ) ≠ 0)).norm.const_mul _
  let K : ℝ := 16 * ‖Q‖ + 8 * m + 1
  have hlocal : IntegrableOn W (closedBall (0 : DiracMomentum) K) :=
    by
      have hc := bareWardCutoffTerm_integrableOn_closedBall
        (wardLaplaceKernel_continuous ρ hp 1).measurable
        (fun u => wardLaplaceKernel_mass_bounds ρ hp 1 u) m Q ν K
      apply hc.norm.mono' hW.aestronglyMeasurable
      filter_upwards with k
      rw [Real.norm_of_nonneg (by dsimp [W]; positivity : 0 ≤ W k)]
      exact div_le_self (norm_nonneg _) (by linarith [norm_nonneg k])
  have htail : IntegrableOn W (closedBall (0 : DiracMomentum) K)ᶜ := by
    apply hmajor.integrableOn.mono' hW.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with k hk
    have hknorm : K < ‖k‖ := by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hk
    have hkpos : 0 < ‖k‖ := by dsimp [K] at hknorm; nlinarith [norm_nonneg Q]
    have hQk : 16 * ‖Q‖ ≤ ‖k‖ := by dsimp [K] at hknorm; linarith
    have hmk : 8 * m ≤ ‖k‖ := by dsimp [K] at hknorm; nlinarith [norm_nonneg Q]
    rw [Real.norm_of_nonneg (by dsimp [W]; positivity : 0 ≤ W k)]
    have hsmall := laplace_bare_ward_weighted_cutoff_tail ρ hp m Q k ν hkpos (by linarith [norm_nonneg Q])
    have hlarge := mul_le_mul_of_nonneg_left
      (laplace_bare_ward_scaled_tensor_lower ρ hp hm Q k hkpos hQk hmk)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    apply hsmall.trans
    convert hlarge using 1
    ring
  have hall := hlocal.union htail
  simpa only [union_compl_self, integrableOn_univ] using hall


theorem laplace_bare_ward_integral_eq_nonnegative_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ 1) m Q μ ν))
    (ν : Fin 4) :
    (∫ k, bareWardContracted (wardLaplaceKernel ρ 1) m Q ν k) =
      ∫ k, bareWardRemainder (wardLaplaceKernel ρ 1) m Q ν k := by
  let A := bareWardContracted (wardLaplaceKernel ρ 1) m Q ν
  let J := bareWardRemainder (wardLaplaceKernel ρ 1) m Q ν
  let C := bareWardCutoffTerm (wardLaplaceKernel ρ 1) m Q ν
  have hA : Integrable A := bare_ward_contracted_integrable_all_masses _ m Q hH ν
  have hJ : Integrable J := laplace_bare_ward_remainder_integrable_nonnegative_mass ρ hp hm Q hH ν
  have hC : Measurable C := bareWardCutoffTerm_measurable (wardLaplaceKernel_continuous ρ hp 1).measurable m Q ν
  have hW : Integrable (fun k => ‖C k‖ / (1 + ‖k‖)) :=
    laplace_bare_ward_weighted_cutoff_integrable_nonnegative_mass ρ hp hm Q hH ν
  have hpoint : (fun k => A k - J k) =ᵐ[volume] (fun k => C k - C (k + Q)) := by
    filter_upwards with k
    have hh := bare_ward_pointwise_common_domain (wardLaplaceKernel ρ 1) m Q ν k
    change A k = J k + C k - C (k + Q) at hh
    linear_combination hh
  have hD : Integrable (fun k => C k - C (k + Q)) := by
    apply (hA.sub hJ).congr
    simpa only [Pi.sub_apply] using hpoint
  have hz := integral_translation_difference_eq_zero_of_measurable_weighted hC Q hW hD
  have hz' : (∫ k, A k - J k) = 0 := by rwa [integral_congr_ae hpoint]
  rw [integral_sub hA hJ] at hz'
  exact sub_eq_zero.mp hz'

theorem ward_common_cutoff_nonnegative_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ) {m : ℝ} (hm : 0 ≤ m) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν)) :
    (∀ ν, Integrable (bareWardRemainder (wardLaplaceKernel ρ a) m Q ν)) ∧
    ∀ ν, (∑ μ, (Q μ : ℂ) * ∫ k, bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν k) =
      ∫ k, bareWardRemainder (wardLaplaceKernel ρ a) m Q ν k := by
  rw [wardLaplaceKernel_pushforward] at hH ⊢
  let σ := ρ.map (fun τ : ℝ => a ^ 2 * τ)
  have hσ : ∀ᵐ τ ∂σ, 0 ≤ τ := ward_heat_support_nonnegative ρ hp a
  refine ⟨fun ν => laplace_bare_ward_remainder_integrable_nonnegative_mass σ hσ hm Q hH ν, ?_⟩
  intro ν
  calc
    _ = ∫ k, ∑ μ, (Q μ : ℂ) * bareWardTensor (wardLaplaceKernel σ 1) m Q μ ν k := by
      rw [integral_finset_sum _ (fun μ _ => (hH μ ν).const_mul (Q μ : ℂ))]
      simp only [integral_const_mul]
    _ = ∫ k, bareWardContracted (wardLaplaceKernel σ 1) m Q ν k :=
      integral_congr_ae (bare_ward_tensor_contraction_ae _ m Q ν)
    _ = _ := laplace_bare_ward_integral_eq_nonnegative_mass σ hσ hm Q hH ν

theorem ward_common_cutoff_polarization_nonnegative_mass (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ) (a : ℝ) {m : ℝ} (hm : 0 ≤ m) (e : ℝ) (Q : DiracMomentum)
    (hH : ∀ μ ν, Integrable (bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν)) (ν : Fin 4) :
    (∑ μ, (Q μ : ℂ) * bareWardPolarization (wardLaplaceKernel ρ a) m e Q μ ν) =
      ((-(e ^ 2) * (2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ) *
        ∫ k, bareWardRemainder (wardLaplaceKernel ρ a) m Q ν k := by
  have hh := (ward_common_cutoff_nonnegative_mass ρ hp a hm Q hH).2 ν
  unfold bareWardPolarization
  calc
    _ = ((-(e ^ 2) * (2 * Real.pi) ^ (-4 : ℤ) : ℝ) : ℂ) *
        ∑ μ, (Q μ : ℂ) * ∫ k, bareWardTensor (wardLaplaceKernel ρ a) m Q μ ν k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      ring
    _ = _ := by rw [hh]

end UV
