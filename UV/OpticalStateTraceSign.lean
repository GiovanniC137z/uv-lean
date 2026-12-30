import UV.OpticalStateTracePath

/-! Choose a measurable phase of norm at most one. At zeros the multiplier is zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}

theorem phase_read {f : Z → ℂ} (a : Integrable f μ) :
    ∃ g : Z → ℂ, Measurable g ∧ (∀ z, ‖g z‖ ≤ 1) ∧
      ‖∫ z, g z * f z ∂μ‖ = ∫ z, ‖f z‖ ∂μ := by
  let h := a.aestronglyMeasurable.mk f
  have m : Measurable h := a.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g := fun z => conj (h z) / (‖h z‖ : ℂ)
  have e (z) : g z * h z = (‖h z‖ : ℂ) := by
    by_cases b : h z = 0
    · simp [g,b]
    have t : (‖h z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr b
    unfold g
    rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ t]
  refine ⟨g,(Complex.continuous_conj.measurable.comp m).div (Complex.continuous_ofReal.measurable.comp m.norm),?_,?_⟩
  · intro z
    simp only [g,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    by_cases hz : ‖h z‖ = 0
    · simp [hz]
    rw [div_self hz]
  have u : (∫ z, g z * f z ∂μ) = ∫ z, (‖f z‖ : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [a.aestronglyMeasurable.ae_eq_mk] with z hz
    rw [hz]
    exact e z
  rw [u,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

end UV.OpticalMoment.StateTrace
