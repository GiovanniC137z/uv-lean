import UV.CompletionWeightedRadialPositive
import Lean.Util.CollectAxioms

/-! A normalized lowest state of the constructed weighted radial inverse.

Compactness, the actual positive spectrum and norm attainment produce
the state; a full-domain Rayleigh inequality proves it is lowest. The
Friedrichs identification and uniform source-energy bound are distinct
following obligations, not assumptions in this construction.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2 regularRadial regularRadial_coe)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.WeightedRadial

private theorem radial_constant_one_ne_zero :
    regularRadial (fun _ : ℝ => (1 : ℝ)) continuous_const ≠ 0 := by
  let u := regularRadial (fun _ : ℝ => (1 : ℝ)) continuous_const
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ _ : ℝ, (1 : ℝ) ∂radialMeasure := by
        apply integral_congr_ae
        filter_upwards [regularRadial_coe (fun _ : ℝ => (1 : ℝ)) continuous_const] with r hr
        change ⟪u r, u r⟫_ℝ = 1
        simp only [u, hr, real_inner_self_eq_norm_sq, norm_one, one_pow]
      _ = 1 := by simp [radialMeasure]
  intro hz
  change u = 0 at hz
  norm_num [hz] at hsq

theorem weightedGreen_norm_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    0 < ‖weightedGreenOperator f hf hpos hc hB hbound‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  apply radial_constant_one_ne_zero
  apply weightedGreenOperator_injective f hf hf1 hpos hc hB hbound
  simp [hzero]

theorem weightedRadialOperator_rayleigh_lower (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (u : (weightedRadialOperator f hf hf1 hpos hc hB hbound).domain) :
    ‖weightedGreenOperator f hf hpos hc hB hbound‖⁻¹ * ‖(u : RealRadialL2)‖ ^ 2 ≤
      ⟪weightedRadialOperator f hf hf1 hpos hc hB hbound u, (u : RealRadialL2)⟫_ℝ := by
  let G := weightedGreenOperator f hf hpos hc hB hbound
  let H := weightedRadialOperator f hf hf1 hpos hc hB hbound
  obtain ⟨ι, b, e, he⟩ := weightedGreen_eigenbasis f hf hpos hc hB hbound
  have hepos (i : ι) : 0 < e i := weightedGreen_eigenvalue_pos f hf hf1 hpos hc hB hbound
    hTip (b.orthonormal.ne_zero i) (he i)
  have hGu : G (H u) = u := UV.ExpandedRadialOperator.green_inverse _
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound) u
  have hemax (i : ι) : e i ≤ ‖G‖ := by
    calc
      e i = ‖G (b i)‖ := by
        rw [he i, norm_smul, Real.norm_of_nonneg (hepos i).le,
          b.orthonormal.norm_eq_one i, mul_one]
      _ ≤ ‖G‖ := by simpa only [b.orthonormal.norm_eq_one i, mul_one] using G.le_opNorm (b i)
  have hcoord (i : ι) : ⟪b i, H u⟫_ℝ = (e i)⁻¹ * ⟪b i, (u : RealRadialL2)⟫_ℝ := by
    have hs := (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2 (b i) (H u)
    change ⟪G (b i), H u⟫_ℝ = ⟪b i, G (H u)⟫_ℝ at hs
    rw [he i, real_inner_smul_left, hGu] at hs
    calc
      _ = ⟪b i, (u : RealRadialL2)⟫_ℝ / e i :=
        (eq_div_iff (hepos i).ne').mpr ((mul_comm _ _).trans hs)
      _ = _ := by ring
  have hnorm : HasSum (fun i => ⟪b i, (u : RealRadialL2)⟫_ℝ ^ 2)
      (‖(u : RealRadialL2)‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    convert b.hasSum_inner_mul_inner (u : RealRadialL2) u using 1
    funext i
    rw [real_inner_comm (u : RealRadialL2) (b i)]
    ring
  have henergy : HasSum (fun i => (e i)⁻¹ * ⟪b i, (u : RealRadialL2)⟫_ℝ ^ 2)
      ⟪H u, (u : RealRadialL2)⟫_ℝ := by
    convert b.hasSum_inner_mul_inner (H u) (u : RealRadialL2) using 1
    funext i
    rw [← real_inner_comm (H u) (b i), hcoord i]
    ring
  have hineq := (hnorm.summable.mul_left ‖G‖⁻¹).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_right
      (show ‖G‖⁻¹ ≤ (e i)⁻¹ by
        simpa only [one_div] using one_div_le_one_div_of_le (hepos i) (hemax i))
      (sq_nonneg ⟪b i, (u : RealRadialL2)⟫_ℝ))
    henergy.summable
  simpa only [tsum_mul_left, hnorm.tsum_eq, henergy.tsum_eq] using hineq

/-- Norm attainment gives an actual normalized eigenstate, and the
Rayleigh inequality compares it with every vector in the full inverse
domain. It is not an assumed ground-state record. -/
theorem weightedRadialOperator_ground_state (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop) :
    ∃ E : ℝ, 0 < E ∧
      ∃ u : (weightedRadialOperator f hf hf1 hpos hc hB hbound).domain,
        ‖(u : RealRadialL2)‖ = 1 ∧
        weightedRadialOperator f hf hf1 hpos hc hB hbound u = E • (u : RealRadialL2) ∧
        ∀ v : (weightedRadialOperator f hf hf1 hpos hc hB hbound).domain,
          E * ‖(v : RealRadialL2)‖ ^ 2 ≤
            ⟪weightedRadialOperator f hf hf1 hpos hc hB hbound v, (v : RealRadialL2)⟫_ℝ := by
  let G := weightedGreenOperator f hf hpos hc hB hbound
  have hN : 0 < ‖G‖ := weightedGreen_norm_pos f hf hf1 hpos hc hB hbound
  obtain ⟨e, henorm, v, hv, hev⟩ := UV.CollarEigenmode.compact_symmetric_eigenvector G
    (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).1
    (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2 (norm_pos_iff.mp hN)
  have hep : 0 < e := weightedGreen_eigenvalue_pos f hf hf1 hpos hc hB hbound hTip hv hev
  rw [abs_of_pos hep] at henorm
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ hvnorm]
  have hGw : G w = ‖G‖ • w := by
    dsimp only [w]
    rw [map_smul, hev, henorm, smul_smul, smul_smul, mul_comm]
  have hmem : w ∈ (weightedRadialOperator f hf hf1 hpos hc hB hbound).domain :=
    UV.ExpandedRadialOperator.eigenvector_mem_domain G
      (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound) hN.ne' hGw
  refine ⟨‖G‖⁻¹, inv_pos.mpr hN, ⟨w, hmem⟩, hw, ?_, ?_⟩
  · exact UV.ExpandedRadialOperator.inverse_eigenvector G
      (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound) hN.ne' hGw hmem
  · exact weightedRadialOperator_rayleigh_lower f hf hf1 hpos hc hB hbound hTip

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial ground-state audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.weightedGreen_norm_pos,
    `UV.WeightedRadial.weightedRadialOperator_rayleigh_lower,
    `UV.WeightedRadial.weightedRadialOperator_ground_state]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial ground-state root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial ground-state axiom {dependency}"
  Lean.logInfo m!"Weighted radial ground-state roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial ground-state namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial ground-state transitive axioms: {state.axioms.toList}"
