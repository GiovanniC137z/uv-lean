import UV.CompletionWeightedRadialMollifierLimits
import UV.CompletionFormCoreEnergyCriterion
import Lean.Util.CollectAxioms

/-! The original weighted smooth core is dense in the constructed closed form.

Compact C1 functions enter the closure of the original vector/energy
pairs by actual interior mollification. Actual eigenmodes then enter
that same closure by the endpoint cutoffs. The spectral cross term
upgrades these approximations to convergence in the complete form graph.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open UV.ExpandedRadialOperator (radialTests radialCutoff radialCutoff_smooth
  radialCutoff_tsupport)
open scoped Topology ContDiff InnerProductSpace

namespace UV.WeightedRadial

def weightedEnergyPairs (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) :
    Set (RealRadialL2 × ℝ) :=
  UV.PositiveInverseForm.energyPairs (weightedTestEmbedding f hf)
    (fun ψ => weightedEnergy f c ψ)

theorem test_embedding_eq_weightedStateVector (f : ℝ → ℝ) (hf : Continuous f)
    (ψ : radialTests) :
    weightedTestEmbedding f hf ψ = weightedStateVector f hf ψ ψ.property.1.continuous := rfl

theorem compact_interior_mollifier_interval (u : ℝ → ℝ)
    (hs : tsupport u ⊆ Ioo (0 : ℝ) 1) :
    ∃ δ a b : ℝ, 0 < δ ∧ 0 < a - δ ∧ b + δ < 1 ∧ tsupport u ⊆ Icc a b := by
  let K := insert (1 / 2 : ℝ) (tsupport u)
  have hK : IsCompact K :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport u)
      (hs.trans Ioo_subset_Icc_self)).insert (1 / 2)
  have hsub : K ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases hx with rfl | hx
    · norm_num
    · exact hs hx
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  have ha0 := (hsub ha).1
  have hb1 := (hsub hb).2
  let δ := min (a / 4) ((1 - b) / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  refine ⟨δ, a, b, hδ, ?_, ?_, ?_⟩
  · have h := min_le_left (a / 4) ((1 - b) / 4)
    dsimp only [δ]
    linarith
  · have h := min_le_right (a / 4) ((1 - b) / 4)
    dsimp only [δ]
    linarith
  · intro x hx
    exact ⟨hmin (mem_insert_of_mem _ hx), hmax (mem_insert_of_mem _ hx)⟩

theorem compact_C1_energy_pair_in_closure (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ)
    (u : ℝ → ℝ) (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ Ioo (0 : ℝ) 1) :
    (weightedStateVector f hf u hu.continuous, weightedEnergy f c u) ∈
      closure (weightedEnergyPairs f hf c) := by
  obtain ⟨δ, a, b, hδ, ha, hb, hsab⟩ := compact_interior_mollifier_interval u hs
  have hcompact : HasCompactSupport u :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport u) (hs.trans Ioo_subset_Icc_self)
  let v (n : ℕ) : radialTests := ⟨radialMollify δ hδ n u,
    radialMollify_is_original_test δ hδ n u hu.continuous ha hb hsab⟩
  have hlim := radialMollify_weighted_limits f hf hpos c u hu hcompact hδ ha hsab
  apply isClosed_closure.mem_of_tendsto (b := (atTop : Filter ℕ)) (hlim.1.prodMk_nhds hlim.2)
  refine Eventually.of_forall fun n => subset_closure ?_
  exact ⟨v n, rfl⟩

theorem flux_state_C1_interior (f ψ η : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < f r)
    (hψ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ ((f r)⁻¹ * η r) r)
    (hη : ContinuousOn η (Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 ψ (Ioo (0 : ℝ) 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun r hr => (hψ r hr).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  apply contDiffOn_zero.mpr
  exact ((hf.continuousOn.inv₀ fun r hr => (hpos r hr).ne').mul hη).congr
    fun r hr => (hψ r hr).deriv

theorem cutoff_C1 {u χ : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Ioo (0 : ℝ) 1))
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (0 : ℝ) 1) :
    ContDiff ℝ 1 (fun r => χ r * u r) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r ∈ tsupport χ
  · exact (hχ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.mul
      (hu.contDiffAt (isOpen_Ioo.mem_nhds (hs hr)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hr] with x hx
    change χ x = 0 at hx
    simp only [hx, zero_mul]

theorem weighted_cutoff_state_tendsto (f : ℝ → ℝ) (hf : Continuous f)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun t : ℝ => weightedStateVector f hf (fun r => radialCutoff t r * ψ r)
      ((radialCutoff_smooth t).continuous.mul hψ)) atTop
      (𝓝 (weightedStateVector f hf ψ hψ)) := by
  have h := UV.ExpandedRadialOperator.cutoff_l2_tendsto
    (fun r => sqrt (f r) * ψ r) (hf.sqrt.mul hψ)
  convert h using 1
  funext t
  apply Lp.ext
  filter_upwards [weightedStateVector_coe f hf _ ((radialCutoff_smooth t).continuous.mul hψ),
    regularRadial_coe (fun r => radialCutoff t r * (sqrt (f r) * ψ r))
      ((radialCutoff_smooth t).continuous.mul (hf.sqrt.mul hψ))] with r hL hR
  rw [hL, hR]
  ring

/-- Every actual nonzero eigenmode can be approximated by the original
smooth weighted tests with the correct energy. -/
theorem weighted_eigenmode_energy_pair_in_closure (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B e A : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (hA : 0 ≤ A) (hfA : ∀ r ∈ Ioo (0 : ℝ) 1, f r ≤ A * r ^ 3)
    (he : e ≠ 0) (u : RealRadialL2)
    (hEig : weightedGreenOperator f hf hpos hc hB hbound u = e • u) :
    (u, e⁻¹ * ‖u‖ ^ 2) ∈ closure (weightedEnergyPairs f hf c) := by
  obtain ⟨ψ, η, K, hC, h0, h1, hRep, hDψ, hDη, hFlux, hInt, hEnergy⟩ :=
    weightedGreen_eigenmode_energy_data f hf hpos hc hB hbound hTip he u hEig
  have hK : 0 ≤ K := (abs_nonneg (η (1 / 2))).trans (hFlux (1 / 2) (by norm_num))
  obtain ⟨M, hM, hEndpoint⟩ := weighted_state_endpoint_linear f ψ η hf hpos hC h1 hDψ
    hA hK hfA hFlux
  have hψC1 := flux_state_C1_interior f ψ η hf (fun r hr => hpos r hr.1) hDψ
    (fun r hr => (hDη r hr).continuousAt.continuousWithinAt)
  have hU : weightedStateVector f hf ψ hC = u := by
    apply Lp.ext
    filter_upwards [weightedStateVector_coe f hf ψ hC, hRep] with r hs hu
    exact hs.trans hu.symm
  have hE := weighted_cutoff_energy_tendsto f ψ hf (fun r hr => hpos r hr.1) hC
    (fun r hr => (hDψ r hr).differentiableAt) c hInt hM
    (fun r hr => (hEndpoint r hr).1) (fun r hr => (hEndpoint r hr).2)
  have hL := weighted_cutoff_state_tendsto f hf ψ hC
  rw [hEnergy] at hE
  rw [hU] at hL
  apply isClosed_closure.mem_of_tendsto (b := (atTop : Filter ℝ)) (hL.prodMk_nhds hE)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact compact_C1_energy_pair_in_closure f hf hpos c _
    (cutoff_C1 hψC1 (radialCutoff_smooth t) (radialCutoff_tsupport ht))
    (tsupport_mul_subset_left.trans (radialCutoff_tsupport ht))

/-- Closure of the literal smooth test form, with its f(r)dr norm and
its exact charged energy, is the derived spectral form of the actual
Green inverse. All endpoint and smoothing approximations are proved. -/
theorem weighted_friedrichs_form_closure {ι : Type*} (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B A : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (hA : 0 ≤ A) (hfA : ∀ r ∈ Ioo (0 : ℝ) 1, f r ≤ A * r ^ 3)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hEig : ∀ i, weightedGreenOperator f hf hpos hc hB hbound (b i) = e i • b i) :
    (UV.PositiveInverseForm.testPairs b e (weightedTestEmbedding f hf)).topologicalClosure =
      UV.PositiveInverseForm.formGraph b e := by
  have he (i : ι) : 0 < e i := weightedGreen_eigenvalue_pos f hf hf1 hpos hc hB hbound
    hTip (b.orthonormal.ne_zero i) (hEig i)
  apply UV.PositiveInverseForm.form_core_of_energy_approximation b e he
    (weightedTestEmbedding f hf) (fun ψ => weightedEnergy f c ψ)
    (weighted_test_form_lift f hf hf1 hpos hc hB hbound hTip b e hEig)
  intro i
  simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one, weightedEnergyPairs] using
    weighted_eigenmode_energy_pair_in_closure f hf hpos hc hB hbound hTip hA hfA
      (he i).ne' (b i) (hEig i)

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted Friedrichs form core audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.test_embedding_eq_weightedStateVector,
    `UV.WeightedRadial.compact_interior_mollifier_interval,
    `UV.WeightedRadial.compact_C1_energy_pair_in_closure,
    `UV.WeightedRadial.flux_state_C1_interior,
    `UV.WeightedRadial.cutoff_C1,
    `UV.WeightedRadial.weighted_cutoff_state_tendsto,
    `UV.WeightedRadial.weighted_eigenmode_energy_pair_in_closure,
    `UV.WeightedRadial.weighted_friedrichs_form_closure]
  for name in roots do
    unless env.contains name do throwError "Missing weighted Friedrichs form core root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted Friedrichs form core axiom {dependency}"
  Lean.logInfo m!"Weighted Friedrichs form core roots passed: {roots.size}"
  Lean.logInfo m!"Weighted Friedrichs form core namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted Friedrichs form core transitive axioms: {state.axioms.toList}"
