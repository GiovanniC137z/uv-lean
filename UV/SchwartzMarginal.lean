import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod

/-! An actual marginal of a Schwartz function is continuous and integrable.
The uniform integrable majorant is derived from Schwartz seminorms, rather
than supplied as an assumption about the desired Fourier slice. -/

noncomputable section
open MeasureTheory
open scoped SchwartzMap

namespace UV

variable {n : ℕ}

def schwartzMarginal (ψ : 𝓢(ℝ × (Fin n → ℝ), ℂ)) (s : ℝ) : ℂ :=
  ∫ y : Fin n → ℝ, ψ (s,y)

theorem schwartz_marginal_dominated (ψ : 𝓢(ℝ × (Fin n → ℝ), ℂ)) :
    ∃ B : (Fin n → ℝ) → ℝ, Integrable B ∧ ∀ s y, ‖ψ (s,y)‖ ≤ B y := by
  let N := (volume : Measure (Fin n → ℝ)).integrablePower
  let C := 2 ^ N * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ N 0 ψ)
  refine ⟨fun y => C * (1 + ‖y‖) ^ (-(N : ℝ)),
    (SchwartzMap.integrable_pow_neg_integrablePower volume).const_mul C,?_⟩
  intro s y
  have hp : ‖y‖ ^ N * ‖ψ (s,y)‖ ≤ SchwartzMap.seminorm ℝ N 0 ψ := by
    calc
      _ ≤ ‖(s,y)‖ ^ N * ‖ψ (s,y)‖ := by
        gcongr
        exact norm_snd_le (s,y)
      _ ≤ _ := SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ N (s,y)
  simpa only [pow_zero, one_mul, zero_add] using
    (SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := N)
      (norm_nonneg y) (norm_nonneg (ψ (s,y)))
      (SchwartzMap.norm_le_seminorm ℝ ψ (s,y)) (by simpa only [zero_add] using hp))

theorem schwartz_marginal_slice_integrable
    (ψ : 𝓢(ℝ × (Fin n → ℝ), ℂ)) (s : ℝ) :
    Integrable (fun y : Fin n → ℝ => ψ (s,y)) := by
  obtain ⟨B,hB,hbound⟩ := schwartz_marginal_dominated ψ
  exact hB.mono' (ψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall (hbound s))

theorem schwartz_marginal_continuous (ψ : 𝓢(ℝ × (Fin n → ℝ), ℂ)) :
    Continuous (schwartzMarginal ψ) := by
  obtain ⟨B,hB,hbound⟩ := schwartz_marginal_dominated ψ
  apply continuous_of_dominated
    (fun s => (ψ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s => Filter.Eventually.of_forall (hbound s)) hB
  exact Filter.Eventually.of_forall fun y =>
    ψ.continuous.comp (continuous_id.prodMk continuous_const)

theorem schwartz_marginal_integrable (ψ : 𝓢(ℝ × (Fin n → ℝ), ℂ)) :
    Integrable (schwartzMarginal ψ) := by
  letI : (volume : Measure (ℝ × (Fin n → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact (show Integrable ψ (volume.prod volume) by
    simpa only [Measure.volume_eq_prod] using
      (ψ.integrable : Integrable ψ (volume : Measure (ℝ × (Fin n → ℝ))))).integral_prod_left

end UV
