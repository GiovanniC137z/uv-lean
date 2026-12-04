import UV.CompletionWilsonSoftZeroJets
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-! Differentiation of the actual common-history Wilson integral.

Only measurability in the history variable is required. Measurability
of complex derivatives is proved from a countable difference-quotient
sequence. Cauchy's estimates on the previously constructed uniform
bidiscs provide the domination for both derivatives of the actual
history integral. No unproved continuity of the heat-image readout in
the history parameter is used.
-/

noncomputable section
open MeasureTheory Finset Filter Set Metric
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot

theorem soft_measurable_complex_derivative {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → ℂ → ℂ) (hm : ∀ z, Measurable (fun ω => F ω z))
    (hh : ∀ ω, Differentiable ℂ (F ω)) (z : ℂ) :
    Measurable (fun ω => deriv (F ω) z) := by
  let d : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hd : Tendsto d atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [d, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n => by
        change d n ≠ 0
        exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))
  apply measurable_of_tendsto_metrizable' (atTop : Filter ℕ)
    (fun n => ((hm (z + d n)).sub (hm z)).const_smul (d n)⁻¹)
  apply tendsto_pi_nhds.mpr
  intro ω
  exact ((hh ω z).hasDerivAt.tendsto_slope_zero).comp hd

/-- Pointwise measurable entire families with one uniform bound on
each compact disc may be differentiated under their probability
integral. The derivative itself is integrable. -/
theorem soft_entire_history_jet {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (F : Ω → ℂ → ℂ) (hm : ∀ z, Measurable (fun ω => F ω z))
    (hh : ∀ ω, Differentiable ℂ (F ω))
    (hb : ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, ∀ᵐ ω ∂ν, ∀ z : ℂ, ‖z‖ ≤ r → ‖F ω z‖ ≤ B)
    (z₀ : ℂ) :
    Integrable (fun ω => deriv (F ω) z₀) ν ∧
      HasDerivAt (fun z : ℂ => ∫ ω, F ω z ∂ν) (∫ ω, deriv (F ω) z₀ ∂ν) z₀ := by
  obtain ⟨B, hB⟩ := hb (‖z₀‖ + 2) (by positivity)
  have hi : Integrable (fun ω => F ω z₀) ν :=
    Integrable.of_bound (hm z₀).aestronglyMeasurable B
      (hB.mono fun ω hω => hω z₀ (by linarith))
  have hder : ∀ᵐ ω ∂ν, ∀ z ∈ ball z₀ 1, ‖deriv (F ω) z‖ ≤ B := by
    filter_upwards [hB] with ω hω z hz
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hz' : ‖z - z₀‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hz
      have hn := norm_add_le (z - z₀) z₀
      rw [sub_add_cancel] at hn
      linarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := F ω) (c := z) (R := 1) (C := B) zero_lt_one (hh ω).diffContOnCl
      (fun u hu => by
        have hu' : ‖u - z‖ = 1 := by simpa only [mem_sphere, dist_eq_norm] using hu
        have hn := norm_add_le (u - z) z
        rw [sub_add_cancel] at hn
        exact hω u (by linarith))
    simpa only [div_one] using hc
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := fun z ω => F ω z) (F' := fun z ω => deriv (F ω) z)
    (x₀ := z₀) (ε := 1) (bound := fun _ => B) zero_lt_one
    (Eventually.of_forall fun z => (hm z).aestronglyMeasurable) hi
    (soft_measurable_complex_derivative F hm hh z₀).aestronglyMeasurable hder
    (integrable_const _) (Eventually.of_forall fun ω z _ => (hh ω z).hasDerivAt)

/-- Cauchy differentiation in one source variable is locally uniform
in the other variable. This exposes the intermediate conclusion of
the existing mixed finite-section argument. -/
theorem soft_locally_uniform_partial {I : Type*}
    {F : Finset I → ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ}
    (uniform : TendstoLocallyUniformlyOn F G atTop univ)
    (holY : ∀ s x, Differentiable ℂ (fun y => F s (x, y))) (y : ℂ) :
    TendstoLocallyUniformlyOn
      (fun s x => deriv (fun v => F s (x, v)) y)
      (fun x => deriv (fun v => G (x, v)) y) atTop univ := by
  have gy (x : ℂ) : DifferentiableOn ℂ (fun v => G (x, v)) univ :=
    (uniform.comp (fun v : ℂ => (x, v)) (by simp) (by fun_prop)).differentiableOn
      (Eventually.of_forall fun s => (holY s x).differentiableOn) isOpen_univ
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mpr
  intro K _ hK
  have ht := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp uniform
    (K ×ˢ sphere y 1) (subset_univ _) (hK.prod (isCompact_sphere y 1))
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with s hs x hx
  rw [dist_eq_norm,
    ← Complex.cderiv_eq_deriv isOpen_univ (gy x) zero_lt_one (subset_univ _),
    ← Complex.cderiv_eq_deriv isOpen_univ (holY s x).differentiableOn zero_lt_one (subset_univ _)]
  have difference (v : ℂ) (hv : v ∈ sphere y 1) : ‖G (x, v) - F s (x, v)‖ < ε := by
    simpa only [dist_eq_norm] using hs (x, v) ⟨hx, hv⟩
  simpa only [div_one] using Complex.norm_cderiv_sub_lt zero_lt_one difference
    ((gy x).continuousOn.mono (subset_univ _))
    ((holY s x).continuous.continuousOn)

theorem soft_weight_partial_holomorphic {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) (y : ℂ) :
    Differentiable ℂ (fun x : ℂ => deriv
      (fun v : ℂ => softNonlinearWeight hR M w e h probe q (x, v)) y) := by
  have hu := soft_locally_uniform_partial
    (soft_nonlinear_restored_sections hR M w e h probe q)
    (fun s x => ((soft_nonlinear_cut_weight_contDiff hR M w e h probe q s).differentiable
      (by decide)).comp (by fun_prop : Differentiable ℂ (fun v : ℂ => (x, v)))) y
  exact differentiableOn_univ.mp (hu.differentiableOn
    (Eventually.of_forall fun s => (soft_partial_source_holomorphic
      (contDiff_infty.mp (soft_nonlinear_cut_weight_contDiff hR M w e h probe q s) 2)
      y).differentiableOn) isOpen_univ)

theorem soft_weight_partial_measurable {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (probe : Fin 4) (q : TorusMode) (x y : ℂ) :
    Measurable (fun h : SoftHistory => deriv
      (fun v : ℂ => softNonlinearWeight hR M w e h probe q (x, v)) y) :=
  soft_measurable_complex_derivative
    (fun h v => softNonlinearWeight hR M w e h probe q (x, v))
    (fun v => soft_weight_history_measurable hR M w e probe q (x, v))
    (fun h => (soft_weight_slice_holomorphic hR M w e h probe q).2 x) y

theorem soft_history_first_jet {R M w : ℝ} (hR : 1 ≤ R)
    (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (y x₀ : ℂ) :
    Integrable (fun h => deriv (fun x : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) x₀) ν ∧
      HasDerivAt (fun x : ℂ => softHistoryPartition hR M w e probe q ν (x, y))
        (∫ h, deriv (fun x : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) x₀ ∂ν) x₀ := by
  apply soft_entire_history_jet ν
    (fun h x => softNonlinearWeight hR M w e h probe q (x, y))
    (fun x => soft_weight_history_measurable hR M w e probe q (x, y))
    (fun h => (soft_weight_slice_holomorphic hR M w e h probe q).1 y)
  intro r hr
  obtain ⟨B, _, hb⟩ := soft_nonlinear_weight_bidisc_bound hR hM hw e (add_nonneg hr (norm_nonneg y))
  refine ⟨B, hν.mono fun h hh x hx => (hb h hh probe q (x, y) ?_).1⟩
  exact ⟨hx.trans (le_add_of_nonneg_right (norm_nonneg y)), le_add_of_nonneg_left hr⟩

theorem soft_history_second_jet {R M w : ℝ} (hR : 1 ≤ R)
    (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (x y₀ : ℂ) :
    Integrable (fun h => deriv (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) y₀) ν ∧
      HasDerivAt (fun y : ℂ => softHistoryPartition hR M w e probe q ν (x, y))
        (∫ h, deriv (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) y₀ ∂ν) y₀ := by
  apply soft_entire_history_jet ν
    (fun h y => softNonlinearWeight hR M w e h probe q (x, y))
    (fun y => soft_weight_history_measurable hR M w e probe q (x, y))
    (fun h => (soft_weight_slice_holomorphic hR M w e h probe q).2 x)
  intro r hr
  obtain ⟨B, _, hb⟩ := soft_nonlinear_weight_bidisc_bound hR hM hw e (add_nonneg (norm_nonneg x) hr)
  refine ⟨B, hν.mono fun h hh y hy => (hb h hh probe q (x, y) ?_).1⟩
  exact ⟨le_add_of_nonneg_right hr, hy.trans (le_add_of_nonneg_left (norm_nonneg x))⟩

theorem soft_history_mixed_jet {R M w : ℝ} (hR : 1 ≤ R)
    (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (x₀ y₀ : ℂ) :
    Integrable (fun h => deriv (fun x : ℂ => deriv
      (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) y₀) x₀) ν ∧
      HasDerivAt (fun x : ℂ => deriv
        (fun y : ℂ => softHistoryPartition hR M w e probe q ν (x, y)) y₀)
        (∫ h, deriv (fun x : ℂ => deriv
          (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) y₀) x₀ ∂ν) x₀ := by
  have hbound : ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, ∀ᵐ h ∂ν, ∀ x : ℂ, ‖x‖ ≤ r →
      ‖deriv (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) y₀‖ ≤ B := by
    intro r hr
    obtain ⟨B, _, hb⟩ := soft_nonlinear_weight_bidisc_bound hR hM hw e
      (show 0 ≤ r + ‖y₀‖ + 1 by positivity)
    refine ⟨B, hν.mono fun h hh x hx => ?_⟩
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y))
      (c := y₀) (R := 1) (C := B) zero_lt_one
      ((soft_weight_slice_holomorphic hR M w e h probe q).2 x).diffContOnCl (fun y hy => by
        have hyy : ‖y - y₀‖ = 1 := by simpa only [mem_sphere, dist_eq_norm] using hy
        have hn := norm_add_le (y - y₀) y₀
        rw [sub_add_cancel] at hn
        exact (hb h hh probe q (x, y) ⟨by linarith [norm_nonneg y₀], by linarith⟩).1)
    simpa only [div_one] using hc
  have hjet := soft_entire_history_jet ν
    (fun h x => deriv (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) y₀)
    (fun x => soft_weight_partial_measurable hR M w e probe q x y₀)
    (fun h => soft_weight_partial_holomorphic hR M w e h probe q y₀) hbound x₀
  refine ⟨hjet.1, hjet.2.congr_of_eventuallyEq ?_⟩
  exact Eventually.of_forall fun x =>
    (soft_history_second_jet hR hM hw e probe q ν hν x y₀).2.deriv

theorem soft_history_first_zero {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    HasDerivAt (fun x : ℂ => softHistoryPartition hR M w e probe q ν (x, 0)) 0 0 ∧
      HasDerivAt (fun y : ℂ => softHistoryPartition hR M w e probe q ν (0, y)) 0 0 := by
  have hMp : 0 < M := by linarith
  have first := (soft_history_first_jet hR hMp hw e probe q ν hν 0 0).2
  have second := (soft_history_second_jet hR hMp hw e probe q ν hν 0 0).2
  have hx : (∫ h, deriv (fun x : ℂ => softNonlinearWeight hR M w e h probe q (x, 0)) 0 ∂ν) = 0 := by
    calc
      _ = ∫ _ : SoftHistory, (0 : ℂ) ∂ν := integral_congr_ae
        (hν.mono fun h hh => (soft_nonlinear_first_zero hR hw hM e h hh probe q hq ht).deriv)
      _ = 0 := integral_zero _ _
  have hy : (∫ h, deriv (fun y : ℂ => softNonlinearWeight hR M w e h probe q (0, y)) 0 ∂ν) = 0 := by
    calc
      _ = ∫ _ : SoftHistory, (0 : ℂ) ∂ν := integral_congr_ae
        (hν.mono fun h hh => (soft_nonlinear_second_zero hR hw hM e h hh probe q hq ht).deriv)
      _ = 0 := integral_zero _ _
  exact ⟨first.congr_deriv hx, second.congr_deriv hy⟩

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson history-derivative audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_measurable_complex_derivative,
    `UV.WilsonSoft.soft_entire_history_jet,
    `UV.WilsonSoft.soft_locally_uniform_partial,
    `UV.WilsonSoft.soft_weight_partial_holomorphic,
    `UV.WilsonSoft.soft_weight_partial_measurable,
    `UV.WilsonSoft.soft_history_first_jet,
    `UV.WilsonSoft.soft_history_second_jet,
    `UV.WilsonSoft.soft_history_mixed_jet,
    `UV.WilsonSoft.soft_history_first_zero]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson history-derivative root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson history-derivative axiom {dependency}"
  Lean.logInfo m!"Wilson history-derivative roots passed: {roots.size}"
  Lean.logInfo m!"Wilson history-derivative namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson history-derivative transitive axioms: {state.axioms.toList}"
