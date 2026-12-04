import UV.WilsonFiniteSourceBudget
import UV.WilsonPhotonBoundaryMode

/-! The Bochner coefficients after averaging the common duration. Pointwise
absolute summability of the normal integrals follows by Tonelli from the
stronger integrated bound. The same argument allows bounded external transfers. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Set MeasureTheory Filter UV.FurtherCurvatureShell
open scoped ENNReal ComplexOrder ContDiff Topology

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

private theorem visited_entry_measurable (μ : Measure ℝ) (p : TorusMode) (hp : p ≠ 0) (i j : Fin 4) :
    AEMeasurable (fun L => wilsonVisitedMatrix L p i j) (μ.restrict (Ici 0)) := by
  let z := ‖wilsonIntegerMomentum p‖^2
  have hz : 0 < z := mode_energy_pos hp
  let f := fun L : ℝ => if L = 0 then (1 : ℝ) else 2*(L*z-1+Real.exp (-(L*z)))/(L*z)^2
  have mf : Measurable f := by
    unfold f
    apply Measurable.ite (measurableSet_singleton 0) measurable_const
    fun_prop
  have eq : (fun L => wilsonVisitFactor L z) =ᵐ[μ.restrict (Ici 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
    change 0 ≤ L at hL
    rcases eq_or_lt_of_le hL with h | h
    · simp [← h, f, wilsonVisitFactor]
    · simp [f, wilsonVisitFactor, h.ne', wilson_visit_closed_form h hz]
  have factor := mf.aemeasurable.congr eq.symm
  exact Complex.continuous_ofReal.measurable.comp_aemeasurable
    ((aemeasurable_const.mul factor).div_const _)

theorem coefficient_measurable (μ : Measure ℝ) (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    (C : ℂ) (v : Circulation n t s) :
    AEMeasurable (fun L => G.coefficientAt u m w a b (wilsonVisitedMatrix L) C v) (μ.restrict (Ici 0)) := by
  by_cases ok : G.Conserved v.1
  · simp only [coefficientAt, fullAmplitude, if_pos ok]
    apply AEMeasurable.const_mul
    apply Finset.aemeasurable_fun_prod
    intro i _
    by_cases hp : v.1 i = 0
    · simp only [bareEdge, if_pos hp]
      exact aemeasurable_const
    · simp only [bareEdge, if_neg hp]
      exact visited_entry_measurable μ _ hp _ _
  · simp only [coefficientAt, fullAmplitude, if_neg ok]
    exact aemeasurable_const

/-- A bounded external readout factor may depend on the shared duration.
After integration, the norm series converges on all original carrier labels. -/
theorem averaged_coefficients (μ : Measure ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1 : ℝ) 2)
    (m w : ℝ) (a b : SpinLabel s r c) (C : ℂ) (weight : ℝ → ℂ) (B : ℝ)
    (mw : AEMeasurable weight (μ.restrict (Ici 0))) (bd : ∀ L, 0 ≤ L → ‖weight L‖ ≤ B)
    (cost : (∫⁻ L in Ici (0 : ℝ), (wilsonVisitBudget L)^n ∂μ) < ⊤) :
    (∀ v, Integrable (fun L => weight L * G.coefficientAt u m w a b (wilsonVisitedMatrix L) C v) (μ.restrict (Ici 0))) ∧
      Summable (fun v => ‖∫ L in Ici (0 : ℝ), weight L * G.coefficientAt u m w a b (wilsonVisitedMatrix L) C v ∂μ‖) := by
  let F := fun v L => weight L * G.coefficientAt u m w a b (wilsonVisitedMatrix L) C v
  have meas v : AEMeasurable (F v) (μ.restrict (Ici 0)) := mw.mul (G.coefficient_measurable μ u m w a b C v)
  have total : (∑' v, ∫⁻ L in Ici (0 : ℝ), ‖F v L‖ₑ ∂μ) < ⊤ := by
    rw [← lintegral_tsum (fun v => (meas v).enorm)]
    apply lt_of_le_of_lt (b := ENNReal.ofReal B * ∫⁻ L in Ici (0 : ℝ), G.graphSum u m w a b (wilsonVisitedMatrix L) C ∂μ)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
      rw [graphSum, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro v
      exact (enorm_mul _ _).le.trans (mul_le_mul_right' ((ofReal_norm_eq_enorm _).symm.le.trans
        (ENNReal.ofReal_le_ofReal (bd L hL))) _)
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (G.integrated_graph_budget μ hu hs m w a b C cost)
  refine ⟨fun v => ⟨(meas v).aestronglyMeasurable, (ENNReal.le_tsum v).trans_lt total⟩,?_⟩
  have bound := (ENNReal.tsum_le_tsum (fun v => enorm_integral_le_lintegral_enorm (μ := μ.restrict (Ici 0)) (F v))).trans_lt total
  simpa only [toReal_enorm, F] using ENNReal.summable_toReal bound.ne

end UV.WilsonCharge.VisitGraph
