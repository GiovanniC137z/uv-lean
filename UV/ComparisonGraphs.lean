import UV.ComparisonInfrared

/-! Actual convergence endpoints for the four local-vertex comparison
integrands. The self-energy and vertex retain their single massless
photon denominator at the loop origin. -/
noncomputable section
open MeasureTheory Set
open scoped Topology BigOperators Matrix.Norms.Operator

namespace UV

theorem polarizationComparisonNumerator_continuous (m : ℝ) (P : DiracMomentum) (μ ν : Fin 4) :
    Continuous (fun q => polarizationComparisonNumerator m P q μ ν) :=
  comparisonTrace.continuous.comp
    (comparisonNumeratorWord_continuous ![euclideanGamma μ,euclideanGamma ν,1] ![0,P] m)

theorem selfEnergyComparisonNumerator_continuous (m : ℝ) (P : DiracMomentum) :
    Continuous (selfEnergyComparisonNumerator m P) :=
  continuous_finset_sum _ fun μ _ =>
    comparisonNumeratorWord_continuous ![euclideanGamma μ,euclideanGamma μ] ![P] m

theorem vertexComparisonNumerator_continuous (m : ℝ) (P P' : DiracMomentum) (ν : Fin 4) :
    Continuous (fun q => vertexComparisonNumerator m P P' q ν) :=
  continuous_finset_sum _ fun μ _ =>
    comparisonNumeratorWord_continuous ![euclideanGamma μ,euclideanGamma ν,euclideanGamma μ] ![P',P] m

theorem boxComparisonNumerator_continuous (m : ℝ) (R : Fin 4 → DiracMomentum) (μ : Fin 4 → Fin 4) :
    Continuous (boxComparisonNumerator m R μ) :=
  comparisonTrace.continuous.comp (comparisonNumeratorWord_continuous
    ![euclideanGamma (μ 0),euclideanGamma (μ 1),euclideanGamma (μ 2),euclideanGamma (μ 3),1] R m)

theorem polarizationComparison_integrable (a M : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (P : DiracMomentum) (μ ν : Fin 4) :
    Integrable (fun q => comparisonFermionWeight a M m ![0,P] q •
      polarizationComparisonNumerator m P q μ ν) := by
  apply comparison_massive_integrable (n := 1) (d := 2) a M
    (fun j => (ha j).le) (ha 0) hM hm ![0,P]
    (fun q => polarizationComparisonNumerator m P q μ ν)
    (polarizationComparisonNumerator_continuous m P μ ν).aestronglyMeasurable
  exact fun q => polarizationComparison_degree_two m (norm_nonneg P) P q (le_refl _) μ ν

theorem selfEnergyComparison_massless_photon_integrable (a M : Fin 1 → ℝ)
    (ha : ∀ j, 0 < a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    {ap Mp : ℝ} (hap : 0 ≤ ap) (hMp : 0 ≤ Mp) (P : DiracMomentum) :
    Integrable (fun q => (comparisonPhotonWeight ap Mp q * comparisonFermionWeight a M m ![P] q) •
      selfEnergyComparisonNumerator m P q) := by
  apply comparison_one_photon_integrable (n := 0) (d := 1) a M
    (fun j => (ha j).le) (ha 0) hM hm ![P] hap hMp (selfEnergyComparisonNumerator m P)
    (selfEnergyComparisonNumerator_continuous m P).aestronglyMeasurable
  intro q
  simpa only [pow_one] using selfEnergyComparison_degree_one m (norm_nonneg P) P q (le_refl _)

theorem vertexComparison_massless_photon_integrable (a M : Fin 2 → ℝ)
    (ha : ∀ j, 0 < a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    {ap Mp : ℝ} (hap : 0 ≤ ap) (hMp : 0 ≤ Mp) (P P' : DiracMomentum) (ν : Fin 4) :
    Integrable (fun q => (comparisonPhotonWeight ap Mp q * comparisonFermionWeight a M m ![P',P] q) •
      vertexComparisonNumerator m P P' q ν) := by
  apply comparison_one_photon_integrable (n := 1) (d := 2) a M
    (fun j => (ha j).le) (ha 0) hM hm ![P',P] hap hMp
    (fun q => vertexComparisonNumerator m P P' q ν)
    (vertexComparisonNumerator_continuous m P P' ν).aestronglyMeasurable
  intro q
  exact vertexComparison_degree_two m (add_nonneg (norm_nonneg P) (norm_nonneg P')) P P' q
    (le_add_of_nonneg_right (norm_nonneg P')) (le_add_of_nonneg_left (norm_nonneg P)) ν

theorem boxComparison_integrable (a M : Fin 4 → ℝ)
    (ha : ∀ j, 0 < a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (R : Fin 4 → DiracMomentum) (μ : Fin 4 → Fin 4) :
    Integrable (fun q => comparisonFermionWeight a M m R q • boxComparisonNumerator m R μ q) := by
  apply comparison_massive_integrable (n := 3) (d := 4) a M
    (fun j => (ha j).le) (ha 0) hM hm R (boxComparisonNumerator m R μ)
    (boxComparisonNumerator_continuous m R μ).aestronglyMeasurable
  exact fun q => boxComparison_degree_four m (norm_nonneg R) R
    (fun j => norm_le_pi_norm R j) μ q

/-- All massive line denominators stay uniformly bounded, independently
of the real external shifts. This is the separate IR fact required before
applying the UV estimates to a massless-photon comparison. -/
theorem comparison_massive_covariance_uniform {m : ℝ} (hm : 0 < m)
    (P q : DiracMomentum) :
    (‖q+P‖^2+m^2)⁻¹ ≤ (m^2)⁻¹ :=
  inv_anti₀ (sq_pos_of_pos hm) (le_add_of_nonneg_left (sq_nonneg _))

theorem comparisonFermionWeight_uniform {n : ℕ} (a M : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (R : Fin n → DiracMomentum) (q : DiracMomentum) :
    comparisonFermionWeight a M m R q ≤ (m^2)⁻¹^n := by
  have h := Finset.prod_le_prod (s := Finset.univ)
    (f := fun j : Fin n => kernel (a j) (M j) (‖q+R j‖^2)/(‖q+R j‖^2+m^2))
    (g := fun _ => (m^2)⁻¹)
    (fun j _ => div_nonneg (kernel_pos _ _ _).le (by positivity))
    (fun j _ => comparison_massive_line_bound (ha j) (hM j) hm (q+R j))
  simpa only [comparisonFermionWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complete actual graph has a common C/|q|² local envelope when
its routed polynomial numerator bounds are uniform on the external set. -/
theorem comparison_one_photon_compact_local_bound {n d : ℕ} (a M : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hM : ∀ j, 0 ≤ M j) {m : ℝ} (hm : 0 < m)
    (R : Fin n → DiracMomentum) {ap Mp : ℝ} (hap : 0 ≤ ap) (hMp : 0 ≤ Mp)
    (N : DiracMomentum → F) {C T : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ q, ‖N q‖ ≤ C*(1+‖q‖^d)) (q : DiracMomentum) (hq : ‖q‖ ≤ T) :
    ‖(comparisonPhotonWeight ap Mp q * comparisonFermionWeight a M m R q) • N q‖ ≤
      ((m^2)⁻¹^n*C*(1+T^d))*(‖q‖^2)⁻¹ := by
  have hp := comparisonPhotonWeight_bounds hap hMp q
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hp.1
    (comparisonFermionWeight_nonneg a M m R q))]
  have hN : ‖N q‖ ≤ C*(1+T^d) :=
    (hbound q).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (pow_le_pow_left₀ (norm_nonneg q) hq d) 1) hC)
  have hw := mul_le_mul hp.2 (comparisonFermionWeight_uniform a M ha hM hm R q)
    (comparisonFermionWeight_nonneg a M m R q) (by positivity)
  exact (mul_le_mul hw hN (norm_nonneg _) (by positivity)).trans_eq (by ring)

end UV
