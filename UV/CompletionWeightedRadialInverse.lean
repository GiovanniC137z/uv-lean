import UV.CompletionWeightedRadialTestData
import UV.ExpandedRadialOperatorInverse
import Lean.Util.CollectAxioms

/-! The global L2 inverse of the actual weighted radial Green kernel.

Every original smooth interior test lies in the range, by the literal
Green identity for its differential force. Density of these weighted
tests and symmetry imply injectivity. The inverse therefore has its
actual range as a dense domain and is closed and self-adjoint.

The Friedrichs form-core identification remains a separate step.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.ExpandedRadialOperator (radialTests inverseOperator rangeVector)
open scoped ContDiff Topology InnerProductSpace

namespace UV.WeightedRadial

theorem radialTest_interval_enclosure (ψ : radialTests) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ r ∈ Icc a b ∧
      tsupport (ψ : ℝ → ℝ) ⊆ Ioo a b := by
  let K := insert r (tsupport (ψ : ℝ → ℝ))
  have hK : IsCompact K :=
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport (ψ : ℝ → ℝ))
      (ψ.property.2.trans Ioo_subset_Icc_self)).insert r
  have hsub : K ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    rcases hx with rfl | hx
    · exact hr
    · exact ψ.property.2 hx
  obtain ⟨a₀, ha₀, hmin⟩ := hK.exists_isMinOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨b₀, hb₀, hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  have ha : 0 < a₀ := (hsub ha₀).1
  have hb : b₀ < 1 := (hsub hb₀).2
  have har : a₀ ≤ r := hmin (mem_insert r _)
  have hrb : r ≤ b₀ := hmax (mem_insert r _)
  refine ⟨a₀ / 2, (b₀ + 1) / 2, by linarith, by linarith,
    ⟨by linarith, by linarith⟩, ?_⟩
  intro s hs
  have has : a₀ ≤ s := hmin (mem_insert_of_mem r hs)
  have hsb : s ≤ b₀ := hmax (mem_insert_of_mem r hs)
  constructor <;> linarith

theorem weightedTest_green_integral (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c : ℝ} (hc : 0 < c)
    (ψ : radialTests) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ s, weightedGreen f c r s * weightedTestForcing f c ψ s ∂radialMeasure) =
      sqrt (f r) * ψ r := by
  obtain ⟨a, b, ha, hb, hab, hs⟩ := radialTest_interval_enclosure ψ hr
  have hρ : tsupport (weightedTestDensity f c ψ) ⊆ Ioo a b :=
    (weightedTestDensity_tsupport f c ψ).trans hs
  have hi : (∫ s, dirichletImageGreen c (profileClock f r) (profileClock f s) *
      weightedTestDensity f c ψ s ∂radialMeasure) =
      ∫ s in a..b, dirichletImageGreen c (profileClock f r) (profileClock f s) *
        weightedTestDensity f c ψ s := by
    rw [intervalIntegral.integral_of_le (hab.1.trans hab.2)]
    change (∫ s in Ioc (0 : ℝ) 1, _) = _
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (fun x hx => ⟨ha.trans hx.1, hx.2.trans hb.le⟩)
    intro s hdiff
    have hz : weightedTestDensity f c ψ s = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hdiff.2 ⟨(hρ h).1, (hρ h).2.le⟩)
    rw [hz, mul_zero]
  calc
    _ = sqrt (f r) *
        ∫ s, dirichletImageGreen c (profileClock f r) (profileClock f s) *
          weightedTestDensity f c ψ s ∂radialMeasure := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hss
      rw [weightedGreen, if_pos ⟨⟨hr.1, hr.2.le⟩, hss⟩, weightedTestForcing]
      field_simp [(Real.sqrt_pos.mpr (hpos s hss.1)).ne']
    _ = sqrt (f r) * ψ r := by
      rw [hi, weightedTest_green_inverse_interval f hf hf1 hpos hc ha hb hab ψ hs]

def weightedForcingVector (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) (ψ : radialTests) : RealRadialL2 :=
  regularRadial (weightedTestForcing f c ψ)
    (weightedTestForcing_continuous f hf hf1 (fun x hx => hpos x hx.1) c ψ)

theorem weightedForcingVector_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) (c : ℝ) (ψ : radialTests) :
    ∀ᵐ r ∂radialMeasure,
      weightedForcingVector f hf hf1 hpos c ψ r = weightedTestForcing f c ψ r :=
  regularRadial_coe _ _

theorem weightedGreen_inverse_on_test (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (ψ : radialTests) :
    weightedGreenOperator f hf hpos hc hB hbound (weightedForcingVector f hf hf1 hpos c ψ) =
      weightedTestEmbedding f hf ψ := by
  have hm : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  apply Lp.ext
  filter_upwards [weightedGreenOperator_coe f hf hpos hc hB hbound
      (weightedForcingVector f hf hf1 hpos c ψ), weightedTestEmbedding_coe f hf ψ, hm]
    with r hr hψ hrmem
  rw [hr, hψ]
  calc
    _ = ∫ s, weightedGreen f c r s * weightedTestForcing f c ψ s ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [weightedForcingVector_coe f hf hf1 hpos c ψ] with s hs
      rw [hs]
    _ = _ := weightedTest_green_integral f hf hf1 hpos hc ψ hrmem

theorem weightedGreenOperator_injective (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    Function.Injective (weightedGreenOperator f hf hpos hc hB hbound) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have horth : u ∈ (LinearMap.range (weightedTestEmbedding f hf))ᗮ := by
    rintro v ⟨ψ, rfl⟩
    have h := (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2
      (weightedForcingVector f hf hf1 hpos c ψ) u
    change ⟪weightedGreenOperator f hf hpos hc hB hbound
      (weightedForcingVector f hf hf1 hpos c ψ), u⟫_ℝ =
        ⟪weightedForcingVector f hf hf1 hpos c ψ,
          weightedGreenOperator f hf hpos hc hB hbound u⟫_ℝ at h
    rw [weightedGreen_inverse_on_test f hf hf1 hpos hc hB hbound, hu, inner_zero_right] at h
    exact h
  rw [weightedTestRange_orthogonal_eq_bot f hf (fun x hx => hpos x hx.1)] at horth
  exact horth

def weightedRadialOperator (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) : RealRadialL2 →ₗ.[ℝ] RealRadialL2 :=
  inverseOperator (weightedGreenOperator f hf hpos hc hB hbound)
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound)

theorem weightedRadialOperator_dense_domain (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    Dense ((weightedRadialOperator f hf hf1 hpos hc hB hbound).domain : Set RealRadialL2) :=
  UV.ExpandedRadialOperator.inverse_domain_dense _
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound)
    (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2

theorem weightedRadialOperator_selfAdjoint (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    IsSelfAdjoint (weightedRadialOperator f hf hf1 hpos hc hB hbound) :=
  UV.ExpandedRadialOperator.inverse_selfAdjoint _
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound)
    (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2

theorem weightedRadialOperator_closed (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    (weightedRadialOperator f hf hf1 hpos hc hB hbound).IsClosed :=
  (weightedRadialOperator_selfAdjoint f hf hf1 hpos hc hB hbound).isClosed

theorem weightedRadialOperator_test_mem (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (ψ : radialTests) :
    weightedTestEmbedding f hf ψ ∈
      (weightedRadialOperator f hf hf1 hpos hc hB hbound).domain :=
  ⟨weightedForcingVector f hf hf1 hpos c ψ,
    weightedGreen_inverse_on_test f hf hf1 hpos hc hB hbound ψ⟩

/-- On the actual weighted test core the self-adjoint inverse equals
the literal conjugated differential expression from the source. -/
theorem weightedRadialOperator_on_test (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) (ψ : radialTests) :
    weightedRadialOperator f hf hf1 hpos hc hB hbound
      ⟨weightedTestEmbedding f hf ψ,
        weightedRadialOperator_test_mem f hf hf1 hpos hc hB hbound ψ⟩ =
      weightedForcingVector f hf hf1 hpos c ψ := by
  apply weightedGreenOperator_injective f hf hf1 hpos hc hB hbound
  exact (UV.ExpandedRadialOperator.green_inverse (weightedGreenOperator f hf hpos hc hB hbound)
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound)
    ⟨_, weightedRadialOperator_test_mem f hf hf1 hpos hc hB hbound ψ⟩).trans
    (weightedGreen_inverse_on_test f hf hf1 hpos hc hB hbound ψ).symm

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial inverse audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.radialTest_interval_enclosure,
    `UV.WeightedRadial.weightedTest_green_integral,
    `UV.WeightedRadial.weightedForcingVector_coe,
    `UV.WeightedRadial.weightedGreen_inverse_on_test,
    `UV.WeightedRadial.weightedGreenOperator_injective,
    `UV.WeightedRadial.weightedRadialOperator_dense_domain,
    `UV.WeightedRadial.weightedRadialOperator_selfAdjoint,
    `UV.WeightedRadial.weightedRadialOperator_closed,
    `UV.WeightedRadial.weightedRadialOperator_test_mem,
    `UV.WeightedRadial.weightedRadialOperator_on_test]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial inverse root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial inverse axiom {dependency}"
  Lean.logInfo m!"Weighted radial inverse roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial inverse namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial inverse transitive axioms: {state.axioms.toList}"
