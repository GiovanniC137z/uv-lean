import UV.CompletionWeightedRadialClassical
import Mathlib.Analysis.InnerProductSpace.Positive
import Lean.Util.CollectAxioms

/-! Positivity of the actual weighted Green operator.

A flux maximum principle rules out every nonpositive Green eigenvalue.
The complete compact symmetric eigenbasis then proves the quadratic
form positive on arbitrary L2 vectors. Pointwise positivity of the
kernel alone is not used as a substitute for operator positivity.
-/

noncomputable section
open MeasureTheory Set Real Filter
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.WeightedRadial

theorem weighted_flux_barrier (p u η : ℝ → ℝ)
    (hp : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < p r)
    (hC : ContinuousOn u (Icc (0 : ℝ) 1)) (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1)
    (hu : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt u (p r * η r) r)
    (hη : ∀ r ∈ Ioo (0 : ℝ) 1, u r < 0 → ∃ z : ℝ, z < 0 ∧ HasDerivAt η z r) :
    ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ u r := by
  intro r hr
  by_contra! hneg
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨r, hr⟩ hC
  have hn : u x < 0 := (hmin hr).trans_lt hneg
  have hxl : 0 < x := lt_of_le_of_ne hx.1 fun he => by rw [← he] at hn; linarith
  have hxr : x < 1 := lt_of_le_of_ne hx.2 fun he => by rw [he] at hn; linarith
  have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hxl, hxr⟩
  have hz := (hmin.isLocalMin (Icc_mem_nhds hxl hxr)).hasDerivAt_eq_zero (hu x hxi)
  have hηx : η x = 0 := (mul_eq_zero.mp hz).resolve_left (hp x hxi).ne'
  have hnear := (hu x hxi).continuousAt (Iio_mem_nhds hn)
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.mp hnear
  let b := min (x + ε / 2) ((x + 1) / 2)
  have hxb : x < b := lt_min (by linarith) (by linarith)
  have hb1 : b < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hwin {t : ℝ} (ht : t ∈ Icc x b) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨hxl.trans_le ht.1, ht.2.trans_lt hb1⟩
  have hnegative {t : ℝ} (ht : t ∈ Icc x b) : u t < 0 := by
    apply hε'
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2.trans (min_le_left (x + ε / 2) ((x + 1) / 2))]
  have hanti : StrictAntiOn η (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x b)
    · intro t ht
      obtain ⟨_, _, hd⟩ := hη t (hwin ht) (hnegative ht)
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      obtain ⟨_, hneg', hd⟩ := hη t (hwin ht') (hnegative ht')
      rwa [hd.deriv]
  have huanti : StrictAntiOn u (Icc x b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x b)
      (hC.mono fun _ ht => ⟨(hwin ht).1.le, (hwin ht).2.le⟩)
    intro t ht
    have ht' := interior_subset ht
    rw [(hu t (hwin ht')).deriv]
    apply mul_neg_of_pos_of_neg (hp t (hwin ht'))
    rw [← hηx]
    exact hanti ⟨le_rfl, hxb.le⟩ ht' (by rw [interior_Icc] at ht; exact ht.1)
  exact (huanti ⟨le_rfl, hxb.le⟩ ⟨hxb.le, le_rfl⟩ hxb).not_ge
    (hmin ⟨hxl.le.trans hxb.le, hb1.le⟩)

theorem weighted_positive_potential_unique (p q ψ η : ℝ → ℝ)
    (hp : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < p r)
    (hq : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < q r)
    (hC : ContinuousOn ψ (Icc (0 : ℝ) 1)) (h0 : ψ 0 = 0) (h1 : ψ 1 = 0)
    (hψ : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (p r * η r) r)
    (hη : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt η (q r * ψ r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1, ψ r = 0 := by
  have hplus := weighted_flux_barrier p ψ η hp hC (by simp [h0]) (by simp [h1]) hψ
    (fun r hr hn => ⟨_, mul_neg_of_pos_of_neg (hq r hr) hn, hη r hr⟩)
  have hminus := weighted_flux_barrier p (fun r => -ψ r) (fun r => -η r) hp hC.neg
    (by simp [h0]) (by simp [h1])
    (fun r hr => by simpa only [mul_neg] using (hψ r hr).neg)
    (fun r hr hn => ⟨_, neg_lt_zero.mpr (mul_pos (hq r hr) (neg_lt_zero.mp hn)),
      (hη r hr).neg⟩)
  intro r hr
  exact le_antisymm (neg_nonneg.mp (hminus r hr)) (hplus r hr)

theorem weightedGreen_eigenvalue_pos (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B e : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    {u : RealRadialL2} (hu : u ≠ 0)
    (hEig : weightedGreenOperator f hf hpos hc hB hbound u = e • u) : 0 < e := by
  have he : e ≠ 0 := UV.ExpandedRadialOperator.eigenvalue_ne_zero _
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound) hu hEig
  obtain ⟨ψ, η, hC, h0, h1, hRep, hψ, hη⟩ :=
    weightedGreen_classical_eigenmode f hf hpos hc hB hbound hTip he u hEig
  by_contra! hn
  have hq (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      0 < c ^ 2 * (f r)⁻¹ - e⁻¹ * f r := by
    have hfirst : 0 < c ^ 2 * (f r)⁻¹ := mul_pos (sq_pos_of_pos hc)
      (inv_pos.mpr (hpos r hr.1))
    have hsecond : e⁻¹ * f r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr hn) (hpos r hr.1).le
    linarith
  have hz := weighted_positive_potential_unique (fun r => (f r)⁻¹)
    (fun r => c ^ 2 * (f r)⁻¹ - e⁻¹ * f r) ψ η
    (fun r hr => inv_pos.mpr (hpos r hr.1)) hq hC.continuousOn h0 h1 hψ hη
  apply hu
  apply Lp.ext
  filter_upwards [hRep, ae_restrict_mem measurableSet_Ioc,
    Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hs hzero
  rw [hr, hz r ⟨hs.1.le, hs.2⟩, mul_zero]
  exact hzero.symm

theorem weightedGreen_eigenbasis (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      ∀ i, weightedGreenOperator f hf hpos hc hB hbound (b i) = e i • b i :=
  UV.WeightedRadialKernel.integralOperator_eigenbasis _

theorem weightedGreen_spectral_form {ι : Type*} (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, weightedGreenOperator f hf hpos hc hB hbound (b i) = e i • b i)
    (u : RealRadialL2) :
    HasSum (fun i => e i * ⟪b i, u⟫_ℝ ^ 2)
      ⟪weightedGreenOperator f hf hpos hc hB hbound u, u⟫_ℝ := by
  convert b.hasSum_inner_mul_inner (weightedGreenOperator f hf hpos hc hB hbound u) u using 1
  funext i
  have hs := (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2 u (b i)
  change ⟪weightedGreenOperator f hf hpos hc hB hbound u, b i⟫_ℝ =
    ⟪u, weightedGreenOperator f hf hpos hc hB hbound (b i)⟫_ℝ at hs
  rw [hs, he, inner_smul_right, real_inner_comm u (b i)]
  ring

theorem weightedGreen_nonneg_form (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop) (u : RealRadialL2) :
    0 ≤ ⟪weightedGreenOperator f hf hpos hc hB hbound u, u⟫_ℝ := by
  obtain ⟨ι, b, e, he⟩ := weightedGreen_eigenbasis f hf hpos hc hB hbound
  rw [← (weightedGreen_spectral_form f hf hpos hc hB hbound b e he u).tsum_eq]
  exact tsum_nonneg fun i => mul_nonneg
    (weightedGreen_eigenvalue_pos f hf hf1 hpos hc hB hbound hTip
      (b.orthonormal.ne_zero i) (he i)).le (sq_nonneg _)

theorem weightedGreen_isPositive (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop) :
    (weightedGreenOperator f hf hpos hc hB hbound).IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, LinearMap.isPositive_iff]
  exact ⟨(weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2,
    weightedGreen_nonneg_form f hf hf1 hpos hc hB hbound hTip⟩

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Weighted radial positivity audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WeightedRadial.weighted_flux_barrier,
    `UV.WeightedRadial.weighted_positive_potential_unique,
    `UV.WeightedRadial.weightedGreen_eigenvalue_pos,
    `UV.WeightedRadial.weightedGreen_eigenbasis,
    `UV.WeightedRadial.weightedGreen_spectral_form,
    `UV.WeightedRadial.weightedGreen_nonneg_form,
    `UV.WeightedRadial.weightedGreen_isPositive]
  for name in roots do
    unless env.contains name do throwError "Missing weighted radial positivity root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved weighted radial positivity axiom {dependency}"
  Lean.logInfo m!"Weighted radial positivity roots passed: {roots.size}"
  Lean.logInfo m!"Weighted radial positivity namespace audit passed: {names.length}"
  Lean.logInfo m!"Weighted radial positivity transitive axioms: {state.axioms.toList}"
