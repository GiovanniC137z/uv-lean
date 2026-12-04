import UV.CompletionChargedReturnMoments
import UV.ChargedHeatPreparation
import UV.RevisionBoundaryHeat

/-! The marked Dirac test uses the midpoint measure. The Wilson inverse
moments are computed with the duration marginal. Tonelli and the sharp
return comparison connect these two distinct measures. -/

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal
open UV.CollarEigenmode UV.ChargedBridge UV.RevisionBoundary

namespace UV.ChargedPreparationMagnetic

/-- The first inverse duration moment controls the inverse square of the
midpoint radius, including the single normalization of the return. -/
theorem midpoint_inverse_square (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (normalizedDuration μ)] (hs : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) 1)
    (h : (∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (L ^ (-(1 : ℝ))) ∂normalizedDuration μ) < ⊤) :
    Integrable (fun r : ℝ => 1 / r ^ 2) μ := by
  have hshort := (lintegral_mono_set (s := Ioc (0 : ℝ) 1) (μ := normalizedDuration μ)
    (f := fun L : ℝ => ENNReal.ofReal (L ^ (-(1 : ℝ)))) Ioc_subset_Ioi_self).trans_lt h
  have hscale : (durationMeasure μ univ)⁻¹ ≠ 0 := by
    intro he
    have hu := measure_univ (μ := normalizedDuration μ)
    simp [normalizedDuration, he] at hu
  rw [normalizedDuration, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    duration_short_moment] at hshort
  have hi : (∫⁻ r, shortReturn 1 r ∂μ) < ⊤ := by
    by_contra! ht
    rw [top_unique ht, ENNReal.mul_top hscale] at hshort
    exact lt_irrefl _ hshort
  have hm := (shared_midpoint_iff μ hs zero_lt_one).mp hi
  have measurableCost : Measurable (fun r : ℝ => 1 / r ^ 2) := by fun_prop
  apply (lintegral_ofReal_ne_top_iff_integrable measurableCost.aestronglyMeasurable
    (ae_of_all μ (fun r : ℝ => by positivity))).mp
  refine (lintegral_congr_ae ?_).trans_ne hm.ne
  filter_upwards [hs] with r hr
  rw [mul_one, Real.rpow_neg hr.1.le, Real.rpow_two, one_div]

/-- Ground and thermal preparations use the same magnetic test with no
unvisited term. The first duration moment already suffices. -/
theorem marked_return_of_duration (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (normalizedDuration μ)] (hs : ∀ᵐ r ∂μ, r ∈ Ioc (0 : ℝ) 1)
    (h : (∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal (L ^ (-(1 : ℝ))) ∂normalizedDuration μ) < ⊤)
    (m : ℝ) {T : ℝ} (hT : 0 < T) :
    zeroVisitCost m T 0 + massWeightedNormalReturn m T μ ≠ ⊤ := by
  apply (marked_and_zero_visit_finiteness m hT 0 μ).mpr
  refine ⟨rfl, ?_, (midpoint_inverse_square μ hs h).integrableOn⟩
  have hn : ∀ᵐ r ∂μ, r ≠ 0 := hs.mono (fun r hr => ne_of_gt hr.1)
  simpa using (ae_iff.mp hn)

theorem ground_marked_return {J : AngularCharge} {E : ℝ} {u g : ℝ → ℝ}
    (h : NormalizedDirichletMode (J : ℤ) E u g) (m : ℝ) {T : ℝ} (hT : 0 < T) :
    zeroVisitCost m T 0 + massWeightedNormalReturn m T (midpointLaw u) ≠ ⊤ := by
  letI := midpoint_probability h.cont h.normalized
  have hE : 0 ≤ E := by linarith only [h.energy_floor, sq_nonneg ((J : ℤ) : ℝ)]
  have hd := charged_mode_normalized_wilson (by exact_mod_cast J.property) hE
    h.cont h.zero h.first h.second h.normalized
  letI := hd.1
  apply marked_return_of_duration _ _ (hd.2.2.1 1 zero_lt_one) m hT
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

private theorem heat_support {ι : Type*} (β : ℝ) (E : ι → ℝ) (u : ι → ℝ → ℝ) :
    ∀ᵐ r ∂normalizeLaw (heatMidpoints β E u), r ∈ Ioc (0 : ℝ) 1 := by
  apply Measure.ae_smul_measure
  apply (Measure.ae_sum_iff' measurableSet_Ioc).mpr
  intro i
  apply Measure.ae_smul_measure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

theorem heat_sector_marked_return (J : AngularCharge) (b : ChargedBasis J)
    {β : ℝ} (hβ : 0 < β) (m : ℝ) {T : ℝ} (hT : 0 < T) :
    zeroVisitCost m T 0 + massWeightedNormalReturn m T
      (normalizeLaw (heatMidpoints β b.energy b.u)) ≠ ⊤ := by
  have h := single_heat_preparation J b hβ
  letI := h.2.2.1
  letI := h.2.2.2.1
  exact marked_return_of_duration _ (heat_support _ _ _) (h.2.2.2.2.2.1 1 zero_lt_one) m hT

theorem all_charges_heat_marked_return (b : (J : AngularCharge) → ChargedBasis J)
    {β : ℝ} (hβ : 0 < β) (m : ℝ) {T : ℝ} (hT : 0 < T) :
    zeroVisitCost m T 0 + massWeightedNormalReturn m T
      (normalizeLaw (heatMidpoints β
        (fun s : (Σ J : AngularCharge, (b J).index) => (b s.1).energy s.2)
        (fun s => (b s.1).u s.2))) ≠ ⊤ := by
  have h := all_charges_heat_preparation b hβ
  letI := h.2.2.1
  letI := h.2.2.2.1
  exact marked_return_of_duration _ (heat_support _ _ _) (h.2.2.2.2.2.1 1 zero_lt_one) m hT

end UV.ChargedPreparationMagnetic

run_cmd do
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ChargedPreparationMagnetic.midpoint_inverse_square,
    `UV.ChargedPreparationMagnetic.marked_return_of_duration,
    `UV.ChargedPreparationMagnetic.ground_marked_return,
    `UV.ChargedPreparationMagnetic.heat_sector_marked_return,
    `UV.ChargedPreparationMagnetic.all_charges_heat_marked_return]
  for name in roots do
    unless env.contains name do throwError "Missing charged magnetic theorem {name}"
  let action : Lean.CollectAxioms.M Unit := do
    for name in roots do Lean.CollectAxioms.collect name
  let (_, st) := (action.run env).run {}
  for axiomName in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "Unapproved dependency {axiomName}"
  Lean.logInfo m!"Charged preparation magnetic roots: {roots.size}; transitive axioms: {st.axioms.toList}"
