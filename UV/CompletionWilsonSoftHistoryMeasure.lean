import UV.CompletionWilsonSoftLogLimit
import UV.WilsonChargeMeasured
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Lean.Util.CollectAxioms

/-! The actual common-history Wilson source and its zero-field law.

Measurability is obtained from the literal signed spatial Fourier
integrals and the ordinary cutoff limit. The history law is allowed
to be any probability law supported on the manuscript's length cube;
the normalized positive weight is constructed from the actual
infinite determinant. Complex-source domination is uniform on every
fixed bidisc, and the source and carrier cutoff may vary together.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set Metric
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

open private boxKernel_measurable from UV.WilsonSoftClosure
open private hop_parameter spin_parameter from UV.WilsonChargeMeasured

private abbrev Slot := FourierSpinSlot
abbrev SoftHistory := Fin 4 → ℝ

theorem soft_continuous_hop_sample (k l : TorusMode) (j : Fin 4) (a : ℝ) (f : SoftPhaseSpace) :
    hopElement k l j a (ContinuousMap.toLp 2 normalizedTorusVolume ℂ f) = sampleHop k l j a f := by
  have hcoef := wilson_basis_coefficient (ContinuousMap.toLp 2 normalizedTorusVolume ℂ f) (k - l)
  rw [wilsonFourierBasis.repr_apply_apply, wilson_basis_mode] at hcoef
  rw [hopElement, hcoef, sampleHop]
  congr 1
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) normalizedTorusVolume] with x hx
  rw [hx]

theorem soft_phase_history_measurable (q : TorusMode) (σ e : ℝ) (j : Fin 4) (z : ℂ × ℂ) :
    Measurable (fun p : SoftHistory × Torus =>
      softNonlinearPhase q (softPhaseGenerator σ e (p.1 j)) z p.2) := by
  simp_rw [soft_nonlinear_phase_apply, softPhaseGenerator]
  have hplus : Measurable (fun p : SoftHistory × Torus => torusCharacter q p.2) := (torusCharacter q).continuous.measurable.comp measurable_snd
  have hminus : Measurable (fun p : SoftHistory × Torus => torusCharacter (-q) p.2) := (torusCharacter (-q)).continuous.measurable.comp measurable_snd
  fun_prop

theorem soft_link_history_measurable (probe : Fin 4) (q : TorusMode) (e : ℝ)
    (axis : Fin 4) (orientation : Bool) (z : ℂ × ℂ) :
    Measurable (fun p : SoftHistory × Torus => softLinkSource probe q e p.1 axis orientation z p.2) := by
  by_cases ha : axis = probe
  · simp only [softLinkSource, if_pos ha]
    exact soft_phase_history_measurable q (if orientation then 1 else -1) e axis z
  · simp only [softLinkSource, if_neg ha]
    exact measurable_const

theorem soft_phase_mean_history_measurable (q : TorusMode) (σ e : ℝ)
    (j : Fin 4) (z : ℂ × ℂ) :
    Measurable (fun h : SoftHistory => softPhaseMean
      (softNonlinearPhase q (softPhaseGenerator σ e (h j)) z)) := by
  simp_rw [soft_phase_mean_integral]
  exact ((soft_phase_history_measurable q σ e j z).stronglyMeasurable.integral_prod_right'
    (ν := normalizedTorusVolume)).measurable

theorem soft_first_trace_history_measurable (R M w e : ℝ)
    (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) :
    Measurable (fun h : SoftHistory => softRestoredFirstTrace R M w e h probe q z) := by
  have kernel (j : Fin 4) : Measurable (fun h : SoftHistory => boxKernel R (h j)) :=
    (boxKernel_measurable R).comp (measurable_pi_apply j)
  have plus := soft_phase_mean_history_measurable q 1 e probe z
  have minus := soft_phase_mean_history_measurable q (-1) e probe z
  unfold softRestoredFirstTrace softRestoredTraceDifference
  fun_prop

theorem soft_hs_entry_history_measurable {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) (i k : Slot) :
    Measurable (fun h : SoftHistory => matrixEntry (softNonlinearHS hR M w e h probe q z) i k) := by
  simp_rw [soft_nonlinear_hs_entry, soft_continuous_hop_sample]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j _
  have forward : Measurable (fun h : SoftHistory => h j / R) := by fun_prop
  have backward : Measurable (fun h : SoftHistory => -(h j) / R) := by fun_prop
  exact ((hop_parameter i.2 k.2 j forward
    (F := fun h x => softLinkSource probe q e h j true z x)
    (soft_link_history_measurable probe q e j true z)).mul
      (spin_parameter j i.1 k.1 1 w (measurable_pi_apply j))).add
    ((hop_parameter i.2 k.2 j backward
    (F := fun h x => softLinkSource probe q e h j false z x)
      (soft_link_history_measurable probe q e j false z)).mul
        (spin_parameter j i.1 k.1 (-1) w (measurable_pi_apply j)))

theorem soft_cut_weight_history_measurable {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (probe : Fin 4) (q : TorusMode) (s : Finset Slot) (z : ℂ × ℂ) :
    Measurable (fun h : SoftHistory => softNonlinearCutWeight hR M w e h probe q s z) := by
  let A := fun h : SoftHistory => hsSection s (softNonlinearHS hR M w e h probe q z)
  have entries (i k : s) : Measurable (fun h : SoftHistory => A h i k) :=
    soft_hs_entry_history_measurable hR M w e probe q z i.val k.val
  have det : Measurable (fun h : SoftHistory => (1 + A h).det) := by
    simp only [Matrix.det_apply]
    apply Finset.measurable_sum
    intro σ _
    apply Measurable.const_smul
    exact Finset.measurable_prod _ fun i _ => measurable_const.add (entries _ _)
  have tr : Measurable (fun h : SoftHistory => (A h).trace) :=
    Finset.measurable_sum _ fun i _ => entries i i
  exact (Complex.continuous_exp.measurable.comp
    (soft_first_trace_history_measurable R M w e probe q z)).mul
      (det.mul (Complex.continuous_exp.measurable.comp tr.neg))

theorem soft_weight_history_measurable {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (probe : Fin 4) (q : TorusMode) (z : ℂ × ℂ) :
    Measurable (fun h : SoftHistory => softNonlinearWeight hR M w e h probe q z) := by
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset Slot))
    (fun s => soft_cut_weight_history_measurable hR M w e probe q s z)
  apply tendsto_pi_nhds.mpr
  intro h
  exact restored_cut_joint tendsto_id tendsto_const_nhds

def softHistoryPartition {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ)
    (probe : Fin 4) (q : TorusMode) (ν : Measure SoftHistory) (z : ℂ × ℂ) : ℂ :=
  ∫ h, softNonlinearWeight hR M w e h probe q z ∂ν

def softHistoryCutPartition {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ)
    (probe : Fin 4) (q : TorusMode) (ν : Measure SoftHistory)
    (s : Finset TorusMode) (z : ℂ × ℂ) : ℂ :=
  ∫ h, softNonlinearCutWeight hR M w e h probe q (spinBox s) z ∂ν

theorem soft_history_source_integrable {R M w : ℝ} (hR : 1 ≤ R)
    (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (z : ℂ × ℂ) :
    Integrable (fun h => softNonlinearWeight hR M w e h probe q z) ν ∧
      ∀ s : Finset Slot, Integrable (fun h => softNonlinearCutWeight hR M w e h probe q s z) ν := by
  let r := ‖z.1‖ + ‖z.2‖
  have hr : 0 ≤ r := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hz : ‖z.1‖ ≤ r ∧ ‖z.2‖ ≤ r := ⟨le_add_of_nonneg_right (norm_nonneg _),
    le_add_of_nonneg_left (norm_nonneg _)⟩
  obtain ⟨B, _, hb⟩ := soft_nonlinear_weight_bidisc_bound hR hM hw e hr
  exact ⟨Integrable.of_bound (soft_weight_history_measurable hR M w e probe q z).aestronglyMeasurable B
    (hν.mono fun h hh => (hb h hh probe q z hz).1),
    fun s => Integrable.of_bound
      (soft_cut_weight_history_measurable hR M w e probe q s z).aestronglyMeasurable B
      (hν.mono fun h hh => (hb h hh probe q z hz).2 s)⟩

theorem soft_history_zero_partition_positive {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    (softHistoryPartition hR M w e probe q ν (0, 0)).im = 0 ∧
      0 < (softHistoryPartition hR M w e probe q ν (0, 0)).re := by
  have hMp : 0 < M := by linarith
  have hi := (soft_history_source_integrable hR hMp hw e probe q ν hν (0, 0)).1
  have hp : ∀ᵐ h ∂ν, (softNonlinearWeight hR M w e h probe q (0, 0)).im = 0 ∧
      0 < (softNonlinearWeight hR M w e h probe q (0, 0)).re :=
    hν.mono fun h hh => soft_zero_weight_positive hR hw hM e h hh probe q
  constructor
  · unfold softHistoryPartition
    change RCLike.im (∫ h, softNonlinearWeight hR M w e h probe q (0, 0) ∂ν) = 0
    rw [← integral_im hi]
    exact (integral_congr_ae (hp.mono fun _ hh => hh.1)).trans (integral_zero _ _)
  · unfold softHistoryPartition
    change 0 < RCLike.re (∫ h, softNonlinearWeight hR M w e h probe q (0, 0) ∂ν)
    rw [← integral_re hi]
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hh => hh.2.le) hi.re).mpr
    have he : Function.support (fun h => (softNonlinearWeight hR M w e h probe q (0, 0)).re)
        =ᵐ[ν] Set.univ := by
      filter_upwards [hp] with h hh
      exact propext ⟨fun _ => trivial, fun _ => hh.2.ne'⟩
    rw [measure_congr he, measure_univ]
    exact zero_lt_one

theorem soft_history_partition_cutoff_limit {R M w : ℝ} (hR : 1 ≤ R)
    (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (z : ℂ × ℂ) :
    Tendsto (fun s => softHistoryCutPartition hR M w e probe q ν s z) atTop
      (𝓝 (softHistoryPartition hR M w e probe q ν z)) := by
  let r := ‖z.1‖ + ‖z.2‖
  obtain ⟨B, _, hb⟩ := soft_nonlinear_weight_bidisc_bound hR hM hw e
    (show 0 ≤ r from add_nonneg (norm_nonneg _) (norm_nonneg _))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun s =>
      (soft_cut_weight_history_measurable hR M w e probe q (spinBox s) z).aestronglyMeasurable)
    (Eventually.of_forall fun s => hν.mono fun h hh => (hb h hh probe q z
      ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩).2 (spinBox s))
    (integrable_const _)
  exact Eventually.of_forall fun h => restored_cut_joint spin_exhaust tendsto_const_nhds

theorem soft_history_joint_cutoff_limit {R M w : ℝ} (hR : 1 ≤ R)
    (hM : 0 < M) (hw : 0 ≤ w) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (z₀ : ℂ × ℂ) :
    Tendsto (fun p : Finset TorusMode × (ℂ × ℂ) =>
      softHistoryCutPartition hR M w e probe q ν p.1 p.2) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (softHistoryPartition hR M w e probe q ν z₀)) := by
  let l : Filter (Finset TorusMode × (ℂ × ℂ)) := atTop ×ˢ 𝓝 z₀
  let F (p : Finset TorusMode × (ℂ × ℂ)) (h : SoftHistory) :=
    softNonlinearCutWeight hR M w e h probe q (spinBox p.1) p.2
  let G (h : SoftHistory) := softNonlinearWeight hR M w e h probe q z₀
  have left : Tendsto (Prod.fst : Finset TorusMode × (ℂ × ℂ) → _) l atTop := tendsto_fst
  have right : Tendsto (Prod.snd : Finset TorusMode × (ℂ × ℂ) → _) l (𝓝 z₀) := tendsto_snd
  let r := ‖z₀.1‖ + ‖z₀.2‖ + 1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  obtain ⟨B, _, hb⟩ := soft_nonlinear_weight_bidisc_bound hR hM hw e hr
  have near₁ : ∀ᶠ z : ℂ × ℂ in 𝓝 z₀, ‖z.1‖ < r :=
    (continuous_fst.norm.tendsto z₀).eventually_lt tendsto_const_nhds
      (by dsimp [r]; linarith [norm_nonneg z₀.2])
  have near₂ : ∀ᶠ z : ℂ × ℂ in 𝓝 z₀, ‖z.2‖ < r :=
    (continuous_snd.norm.tendsto z₀).eventually_lt tendsto_const_nhds
      (by dsimp [r]; linarith [norm_nonneg z₀.1])
  change Tendsto (fun p => ∫ h, F p h ∂ν) l (𝓝 (∫ h, G h ∂ν))
  refine tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (l := l) (F := F) (f := G) (fun _ => B) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun p =>
      (soft_cut_weight_history_measurable hR M w e probe q (spinBox p.1) p.2).aestronglyMeasurable
  · filter_upwards [right.eventually near₁, right.eventually near₂] with p hx hy
    exact hν.mono fun h hh => (hb h hh probe q p.2 ⟨hx.le, hy.le⟩).2 (spinBox p.1)
  · refine Eventually.of_forall fun h => restored_cut_joint
      (s := fun p : Finset TorusMode × (ℂ × ℂ) => spinBox p.1)
      (a := fun p => softRestoredSource hR M w e h probe q p.2)
      (b := softRestoredSource hR M w e h probe q z₀) (spin_exhaust.comp left) ?_
    exact ((soft_restored_source_contDiff hR M w e h probe q).continuous.tendsto z₀).comp right

def softHistoryZeroLaw {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ)
    (probe : Fin 4) (q : TorusMode) (ν : Measure SoftHistory) : Measure SoftHistory :=
  ν.tilted (fun h => Real.log (softNonlinearWeight hR M w e h probe q (0, 0)).re)

theorem soft_history_zero_law_probability {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    IsProbabilityMeasure (softHistoryZeroLaw hR M w e probe q ν) := by
  have hMp : 0 < M := by linarith
  apply isProbabilityMeasure_tilted
  apply (soft_history_source_integrable hR hMp hw e probe q ν hν (0, 0)).1.re.congr
  filter_upwards [hν] with h hh
  exact (Real.exp_log (soft_zero_weight_positive hR hw hM e h hh probe q).2).symm

theorem soft_history_zero_law_support {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ)
    (probe : Fin 4) (q : TorusMode) (ν : Measure SoftHistory)
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    ∀ᵐ h ∂softHistoryZeroLaw hR M w e probe q ν, ∀ j, h j ∈ Icc (1 : ℝ) 2 :=
  (tilted_absolutelyContinuous ν _).ae_le hν

theorem soft_history_zero_law_integral {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ) (probe : Fin 4) (q : TorusMode)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) (f : SoftHistory → ℝ) :
    ∫ h, f h ∂softHistoryZeroLaw hR M w e probe q ν =
      (∫ h, (softNonlinearWeight hR M w e h probe q (0, 0)).re * f h ∂ν) /
        (softHistoryPartition hR M w e probe q ν (0, 0)).re := by
  have hMp : 0 < M := by linarith
  have he : (fun h => Real.exp (Real.log (softNonlinearWeight hR M w e h probe q (0, 0)).re))
      =ᵐ[ν] (fun h => (softNonlinearWeight hR M w e h probe q (0, 0)).re) :=
    hν.mono fun h hh => Real.exp_log (soft_zero_weight_positive hR hw hM e h hh probe q).2
  have den : (∫ h, Real.exp (Real.log (softNonlinearWeight hR M w e h probe q (0, 0)).re) ∂ν) =
      (softHistoryPartition hR M w e probe q ν (0, 0)).re := by
    rw [integral_congr_ae he]
    exact integral_re (soft_history_source_integrable hR hMp hw e probe q ν hν (0, 0)).1
  rw [softHistoryZeroLaw, integral_tilted, den, ← integral_div]
  apply integral_congr_ae
  filter_upwards [he] with h hh
  rw [hh, smul_eq_mul]
  ring

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson common-history measure audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_continuous_hop_sample,
    `UV.WilsonSoft.soft_first_trace_history_measurable,
    `UV.WilsonSoft.soft_hs_entry_history_measurable,
    `UV.WilsonSoft.soft_cut_weight_history_measurable,
    `UV.WilsonSoft.soft_weight_history_measurable,
    `UV.WilsonSoft.soft_history_source_integrable,
    `UV.WilsonSoft.soft_history_zero_partition_positive,
    `UV.WilsonSoft.soft_history_partition_cutoff_limit,
    `UV.WilsonSoft.soft_history_joint_cutoff_limit,
    `UV.WilsonSoft.soft_history_zero_law_probability,
    `UV.WilsonSoft.soft_history_zero_law_support,
    `UV.WilsonSoft.soft_history_zero_law_integral]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson common-history measure root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson common-history measure axiom {dependency}"
  Lean.logInfo m!"Wilson common-history measure roots passed: {roots.size}"
  Lean.logInfo m!"Wilson common-history measure namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson common-history measure transitive axioms: {state.axioms.toList}"
