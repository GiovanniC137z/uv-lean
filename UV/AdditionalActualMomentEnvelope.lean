import UV.GlobalConvergence

/-! The literal actual-moment bound in `eq:anisotropic-integrated-bound`.
The massive line moments are retained instead of replaced by their larger
massless Gamma bounds. The complete remaining-factor envelope, highest
inverse moments, routing determinant and Fourier normalization are explicit. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace UV

/-- The source Q_d(m), with its actual massive denominator and no Fourier factor. -/
def actualLineMoment (ρ : Measure ℝ) (a m d : ℝ) : ℝ :=
  ∫ q : LoopMomentum,
    ‖q‖ ^ d * laplace ρ (a ^ 2 * ‖q‖ ^ 2) / (‖q‖ ^ 2 + m ^ 2)

/-- The complete graph in selected coordinates: `remaining` includes the
numerator and every unselected virtual-line factor. -/
def actualSelectedIntegrand {ι P F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) (a m : ι → ℝ)
    (remaining : P → (ι → LoopMomentum) → F) (p : P) (ℓ : ι → LoopMomentum) : F :=
  (∏ j, laplace (ρ j) ((a j) ^ 2 * ‖ℓ j‖ ^ 2) /
    (‖ℓ j‖ ^ 2 + (m j) ^ 2)) • remaining p ℓ

theorem actualLineMoment_eq_selected_integral (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) (a m d : ℝ) :
    actualLineMoment ρ a m d =
      ∫ q : LoopMomentum, ‖q‖ ^ d * selectedLine ρ a m q := by
  unfold actualLineMoment
  apply integral_congr_ae
  filter_upwards with q
  unfold selectedLine
  rw [positiveLaplace_toReal_eq_laplace ρ hneg hzero (by positivity)]
  ring

theorem actualSelectedIntegrand_eq_selected {ι P F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (hneg : ∀ j, ρ j (Iio 0) = 0) (hzero : ∀ j, ρ j {0} = 0)
    (a m : ι → ℝ) (remaining : P → (ι → LoopMomentum) → F)
    (p : P) (ℓ : ι → LoopMomentum) :
    actualSelectedIntegrand ρ a m remaining p ℓ =
      (∏ j, selectedLine (ρ j) (a j) (m j) (ℓ j)) • remaining p ℓ := by
  unfold actualSelectedIntegrand
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold selectedLine
  rw [positiveLaplace_toReal_eq_laplace (ρ j) (hneg j) (hzero j) (by positivity)]

/-- Integrability is derived from the highest source moment, and the
constant and degree terms split into their actual massive Q values. -/
theorem selectedWeight_integral_eq_actual_moments (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hneg : ρ (Iio 0) = 0) (hzero : ρ {0} = 0) {a d D : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hdD : d ≤ D)
    (hM : inverseMoment ρ (1 + D / 2) < ⊤) (m : ℝ) :
    (∫ q, selectedWeight ρ a m d q) =
      actualLineMoment ρ a m 0 + actualLineMoment ρ a m d := by
  have h0 := selectedLine_integrable_of_highest_moment ρ ha (le_refl 0)
    (hd.trans hdD) hM m
  have hd' := selectedLine_integrable_of_highest_moment ρ ha hd hdD hM m
  have he : selectedWeight ρ a m d =
      (fun q => ‖q‖ ^ (0 : ℝ) * selectedLine ρ a m q +
        ‖q‖ ^ d * selectedLine ρ a m q) := by
    ext q
    simp [selectedWeight, add_mul]
  rw [he, integral_add h0 hd',
    actualLineMoment_eq_selected_integral ρ hneg hzero,
    actualLineMoment_eq_selected_integral ρ hneg hzero]

/-- Exact anisotropic product estimate before the routing factor. No
integrability of a line or graph is an input hypothesis. -/
theorem anisotropic_actual_moment_bound
    {ι A P F : Type*} [Fintype ι] [Fintype A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (hneg : ∀ j, ρ j (Iio 0) = 0) (hzero : ∀ j, ρ j {0} = 0)
    (a m D : ι → ℝ) (d : A → ι → ℝ) (c : A → ℝ)
    (ha : ∀ j, 0 < a j) (hd : ∀ α j, 0 ≤ d α j)
    (hdD : ∀ α j, d α j ≤ D j)
    (hM : ∀ j, inverseMoment (ρ j) (1 + D j / 2) < ⊤)
    (f : P → (ι → LoopMomentum) → F)
    (hf : ∀ p, AEStronglyMeasurable (f p) (Measure.pi fun _ : ι => volume))
    (hb : ∀ p ℓ, ‖f p ℓ‖ ≤ ∑ α, c α *
      ∏ j, selectedWeight (ρ j) (a j) (m j) (d α j) (ℓ j)) :
    ∀ p, Integrable (f p) (Measure.pi fun _ : ι => volume) ∧
      (∫ ℓ, ‖f p ℓ‖ ∂(Measure.pi fun _ : ι => volume)) ≤
        ∑ α, c α * ∏ j,
          (actualLineMoment (ρ j) (a j) (m j) 0 +
            actualLineMoment (ρ j) (a j) (m j) (d α j)) := by
  classical
  have hi (α : A) (j : ι) :
      Integrable (selectedWeight (ρ j) (a j) (m j) (d α j)) :=
    selectedWeight_integrable (ρ j) (ha j) (hd α j) (hdD α j) (hM j) (m j)
  have hp (α : A) : Integrable
      (fun ℓ : ι → LoopMomentum => ∏ j,
        selectedWeight (ρ j) (a j) (m j) (d α j) (ℓ j))
      (Measure.pi fun _ : ι => volume) := Integrable.fintype_prod (hi α)
  have hs : Integrable (fun ℓ : ι → LoopMomentum => ∑ α, c α *
      ∏ j, selectedWeight (ρ j) (a j) (m j) (d α j) (ℓ j))
      (Measure.pi fun _ : ι => volume) :=
    integrable_finset_sum _ fun α _ => (hp α).const_mul (c α)
  intro p
  have hfp := hs.mono' (hf p) (Filter.Eventually.of_forall (hb p))
  refine ⟨hfp, ?_⟩
  calc
    _ ≤ ∫ ℓ, (∑ α, c α * ∏ j,
        selectedWeight (ρ j) (a j) (m j) (d α j) (ℓ j))
        ∂(Measure.pi fun _ : ι => volume) :=
      integral_mono_ae hfp.norm hs (Filter.Eventually.of_forall (hb p))
    _ = _ := by
      rw [integral_finset_sum _ fun α _ => (hp α).const_mul (c α)]
      apply Finset.sum_congr rfl
      intro α _
      rw [integral_const_mul, integral_fintype_prod_eq_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact selectedWeight_integral_eq_actual_moments (ρ j) (hneg j) (hzero j)
        (ha j) (hd α j) (hdD α j) (hM j) (m j)

/-- The source's full complete-integrand hypothesis yields the exact
actual-Q bound with the actual four-dimensional routing Jacobian and Fourier
normalization. Masses may be zero and are never replaced by massless values. -/
theorem optimized_complete_actual_moment_bound
    {ι A P F : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (hneg : ∀ j, ρ j (Iio 0) = 0) (hzero : ∀ j, ρ j {0} = 0)
    (a m D : ι → ℝ) (d : A → ι → ℝ) (c : A → ℝ)
    (ha : ∀ j, 0 < a j) (hd : ∀ α j, 0 ≤ d α j)
    (hdD : ∀ α j, d α j ≤ D j)
    (hM : ∀ j, inverseMoment (ρ j) (1 + D j / 2) < ⊤)
    (C : Matrix ι ι ℝ) (e : (ι → LoopMomentum) ≃L[ℝ] (ι → LoopMomentum))
    (hroute : LinearMap.toMatrix (loopProductBasis ι) (loopProductBasis ι)
      e.toLinearMap = Matrix.kronecker C (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (b : P → (ι → LoopMomentum))
    (remaining : P → (ι → LoopMomentum) → F)
    (hremaining : ∀ p, AEStronglyMeasurable (remaining p)
      (Measure.pi fun _ : ι => volume))
    (henvelope : ∀ p ℓ, ‖remaining p ℓ‖ ≤
      ∑ α, c α * ∏ j, (1 + ‖ℓ j‖ ^ d α j)) :
    ∀ p, Integrable (fun k => actualSelectedIntegrand ρ a m remaining p (e k + b p))
        (Measure.pi fun _ : ι => volume) ∧
      (∫ k, ‖actualSelectedIntegrand ρ a m remaining p (e k + b p)‖ /
        (2 * Real.pi) ^ (4 * Fintype.card ι) ∂(Measure.pi fun _ : ι => volume)) ≤
        |Matrix.det C| ^ (-4 : ℝ) / (2 * Real.pi) ^ (4 * Fintype.card ι) *
          ∑ α, c α * ∏ j,
            (actualLineMoment (ρ j) (a j) (m j) 0 +
              actualLineMoment (ρ j) (a j) (m j) (d α j)) := by
  classical
  let f := actualSelectedIntegrand ρ a m remaining
  have hf (p : P) : AEStronglyMeasurable (f p) (Measure.pi fun _ : ι => volume) := by
    have heq : f p = fun ℓ =>
        (∏ j, selectedLine (ρ j) (a j) (m j) (ℓ j)) • remaining p ℓ := by
      funext ℓ
      exact actualSelectedIntegrand_eq_selected ρ hneg hzero a m remaining p ℓ
    rw [heq]
    apply AEStronglyMeasurable.smul _ (hremaining p)
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro j _
    exact (selectedLine_measurable (ρ j) (a j) (m j)).comp (measurable_pi_apply j)
  have hb (p : P) (ℓ : ι → LoopMomentum) : ‖f p ℓ‖ ≤
      ∑ α, c α * ∏ j, selectedWeight (ρ j) (a j) (m j) (d α j) (ℓ j) := by
    dsimp only [f]
    rw [actualSelectedIntegrand_eq_selected ρ hneg hzero]
    exact complete_envelope_selected_bound ρ a m d c ℓ (remaining p ℓ) (henvelope p ℓ)
  have h := anisotropic_actual_moment_bound ρ hneg hzero a m D d c ha hd hdD hM f hf hb
  have hdet : LinearMap.det e.toLinearMap =
      Matrix.det (Matrix.kronecker C (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [← LinearMap.det_toMatrix (loopProductBasis ι), hroute]
  have hJ : |(LinearMap.det e.toLinearMap)⁻¹| = |Matrix.det C| ^ (-4 : ℝ) := by
    rw [hdet, four_dimensional_routing_jacobian]
  intro p
  refine ⟨routing_integrable (Measure.pi fun _ : ι => volume) e (b p) (h p).1, ?_⟩
  rw [integral_div, routing_integral (Measure.pi fun _ : ι => volume) e (b p)
    (fun ℓ => ‖actualSelectedIntegrand ρ a m remaining p ℓ‖), hJ]
  have hb' := mul_le_mul_of_nonneg_left (h p).2
    (Real.rpow_nonneg (abs_nonneg (Matrix.det C)) (-4))
  convert div_le_div_of_nonneg_right hb'
    (show 0 ≤ (2 * Real.pi) ^ (4 * Fintype.card ι) by positivity) using 1
  ring

/-- An invertible selected matrix itself constructs the routing used in the
exact actual-Q certificate; no routing equivalence is a caller premise. -/
theorem exists_optimized_complete_actual_moment_bound
    {ι A P F : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : ι → Measure ℝ) [∀ j, IsFiniteMeasure (ρ j)]
    (hneg : ∀ j, ρ j (Iio 0) = 0) (hzero : ∀ j, ρ j {0} = 0)
    (a m D : ι → ℝ) (d : A → ι → ℝ) (c : A → ℝ)
    (ha : ∀ j, 0 < a j) (hd : ∀ α j, 0 ≤ d α j)
    (hdD : ∀ α j, d α j ≤ D j)
    (hM : ∀ j, inverseMoment (ρ j) (1 + D j / 2) < ⊤)
    (C : Matrix ι ι ℝ) (hC : Matrix.det C ≠ 0)
    (b : P → (ι → LoopMomentum))
    (remaining : P → (ι → LoopMomentum) → F)
    (hremaining : ∀ p, AEStronglyMeasurable (remaining p)
      (Measure.pi fun _ : ι => volume))
    (henvelope : ∀ p ℓ, ‖remaining p ℓ‖ ≤
      ∑ α, c α * ∏ j, (1 + ‖ℓ j‖ ^ d α j)) :
    ∃ e : (ι → LoopMomentum) ≃L[ℝ] (ι → LoopMomentum),
      LinearMap.toMatrix (loopProductBasis ι) (loopProductBasis ι)
        e.toLinearMap = Matrix.kronecker C (1 : Matrix (Fin 4) (Fin 4) ℝ) ∧
      ∀ p, Integrable (fun k => actualSelectedIntegrand ρ a m remaining p (e k + b p))
          (Measure.pi fun _ : ι => volume) ∧
        (∫ k, ‖actualSelectedIntegrand ρ a m remaining p (e k + b p)‖ /
          (2 * Real.pi) ^ (4 * Fintype.card ι) ∂(Measure.pi fun _ : ι => volume)) ≤
          |Matrix.det C| ^ (-4 : ℝ) / (2 * Real.pi) ^ (4 * Fintype.card ι) *
            ∑ α, c α * ∏ j,
              (actualLineMoment (ρ j) (a j) (m j) 0 +
                actualLineMoment (ρ j) (a j) (m j) (d α j)) := by
  obtain ⟨e, he⟩ := exists_selected_routing C hC
  exact ⟨e, he, optimized_complete_actual_moment_bound ρ hneg hzero a m D d c ha hd hdD hM
    C e he b remaining hremaining henvelope⟩

end UV
