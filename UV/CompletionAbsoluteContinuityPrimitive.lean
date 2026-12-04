import UV.CompletionAbsoluteContinuityNullImage
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Lean.Util.CollectAxioms

/-!
The primitive identity for the literal epsilon-delta AC predicate.  The proof
uses three actual library constructions: uniform integrability for the
integral primitive, Lebesgue differentiation for its almost-everywhere
derivative, and the critical-image theorem.  The null-image property needed
on the remaining exceptional set is proved in the preceding module.
-/

noncomputable section

open Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology

namespace UV.AbsoluteContinuity

/-- Changing a function outside the specified interval does not alter AC. -/
theorem congr_on {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfg : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro I hI hlength
  have heq : (∑ k ∈ Finset.range I.1, dist (g (I.2 k).1) (g (I.2 k).2)) =
      ∑ k ∈ Finset.range I.1, dist (f (I.2 k).1) (f (I.2 k).2) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hfg (hI.1 k hk).1, hfg (hI.1 k hk).2]
  rw [heq]
  exact hcontrol I hI hlength

/-- The Lebesgue measure of the unordered half-open interval is its length. -/
theorem volume_unordered_half_open (a b : ℝ) :
    volume (uIoc a b) = ENNReal.ofReal (dist a b) := by
  simp only [uIoc, Real.volume_Ioc, max_sub_min_eq_abs, Real.dist_eq]
  rw [abs_sub_comm]

/-- An actual globally integrable scalar has an AC interval primitive. -/
theorem integrable_primitive_absoluteContinuous {h : ℝ → ℝ} (hh : Integrable h)
    (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, h t) a b := by
  classical
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ :=
    (memLp_one_iff_integrable.mpr hh).eLpNorm_indicator_le
      (by rfl : (1 : ℝ≥0∞) ≤ 1) (by simp) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n, I⟩ hI hlength
  let U : Set ℝ := ⋃ k ∈ Finset.range n, uIoc (I k).1 (I k).2
  have hU : MeasurableSet U :=
    (Finset.range n).measurableSet_biUnion fun _ _ => measurableSet_uIoc
  have hUmeasure : volume U ≤ ENNReal.ofReal δ := by
    calc
      volume U ≤ ∑ k ∈ Finset.range n, volume (uIoc (I k).1 (I k).2) :=
        measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (∑ k ∈ Finset.range n, dist (I k).1 (I k).2) := by
        simp_rw [volume_unordered_half_open]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hlength.le
  have hnorm : (∫ x in U, ‖h x‖) ≤ ε / 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp
    rw [ofReal_integral_norm_eq_lintegral_enorm hh.integrableOn]
    simpa only [eLpNorm_indicator_eq_eLpNorm_restrict hU,
      eLpNorm_one_eq_lintegral_enorm] using hsmall U hU hUmeasure
  calc
    (∑ k ∈ Finset.range n,
        dist (∫ t in c..(I k).1, h t) (∫ t in c..(I k).2, h t)) ≤
        ∑ k ∈ Finset.range n, ∫ x in uIoc (I k).1 (I k).2, ‖h x‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
        hh.intervalIntegrable hh.intervalIntegrable]
      simpa only [uIoc_comm] using
        (intervalIntegral.norm_integral_le_integral_norm_uIoc
          (f := h) (a := (I k).2) (b := (I k).1))
    _ = ∫ x in U, ‖h x‖ :=
      (integral_biUnion_finset (Finset.range n) (fun _ _ => measurableSet_uIoc)
        hI.2 (fun _ _ => hh.norm.integrableOn)).symm
    _ ≤ ε / 2 := hnorm
    _ < ε := half_lt_self hε

/-- The same result for an interval-integrable scalar, constructed by an
actual zero extension outside the specified interval. -/
theorem interval_primitive_absoluteContinuous {h : ℝ → ℝ} {a b c : ℝ}
    (hh : IntervalIntegrable h volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, h t) a b := by
  let g : ℝ → ℝ := (uIcc a b).indicator h
  have hg : Integrable g :=
    ((intervalIntegrable_iff' (by finiteness)).mp hh).integrable_indicator measurableSet_uIcc
  apply congr_on (integrable_primitive_absoluteContinuous hg c a b)
  intro x hx
  apply intervalIntegral.integral_congr_ae
  filter_upwards with y
  intro hy
  have hyab : y ∈ uIcc a b :=
    (uIoc_subset_uIcc.trans (uIcc_subset_uIcc hc hx)) hy
  exact indicator_of_mem hyab h

/-- An AC function with derivative zero almost everywhere has equal endpoint
values.  The null exceptional set is controlled by AC; the derivative-zero
set is controlled by the actual critical-image theorem. -/
theorem endpoints_equal_of_ae_deriv_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt f 0 x) : f b = f a := by
  classical
  let G : Set ℝ := uIcc a b ∩ {x | HasDerivAt f 0 x}
  let B : Set ℝ := uIcc a b \ {x | HasDerivAt f 0 x}
  have hB : volume B = 0 := by
    have h := (ae_restrict_iff' measurableSet_uIcc).mp hd
    rw [ae_iff] at h
    suffices heq : B = {x | ¬ (x ∈ uIcc a b → HasDerivAt f 0 x)} by simpa only [heq] using h
    ext x
    simp only [B, mem_diff, mem_setOf_eq]
    tauto
  have hBimage : volume (f '' B) = 0 := null_image hf diff_subset hB
  have hGimage : volume (f '' G) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (μ := volume) (f' := fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ))
    · intro x hx
      apply hasFDerivWithinAt_iff_hasDerivWithinAt.mpr
      simpa only [ContinuousLinearMap.zero_apply] using hx.2.hasDerivWithinAt
    · intro _ _
      simp
  have hpartition : uIcc a b = G ∪ B := by
    ext x
    simp only [G, B, mem_inter_iff, mem_union, mem_diff, mem_setOf_eq]
    tauto
  have hwhole : volume (f '' uIcc a b) = 0 := by
    rw [hpartition, image_union]
    exact measure_union_null hGimage hBimage
  have hvalues : volume (uIcc (f a) (f b)) = 0 :=
    measure_mono_null (intermediate_value_uIcc hf.continuousOn) hwhole
  rw [Real.volume_interval] at hvalues
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hvalues))

/-- Fundamental theorem for an AC scalar and a specified integrable
almost-everywhere derivative.  The primitive identity is the conclusion. -/
theorem integral_eq_sub_of_ac_hasDeriv_ae {f h : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hh : IntervalIntegrable h volume a b)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt f (h x) x) :
    (∫ x in a..b, h x) = f b - f a := by
  let P : ℝ → ℝ := fun x => ∫ t in a..x, h t
  have hP : AbsolutelyContinuousOnInterval P a b :=
    interval_primitive_absoluteContinuous hh left_mem_uIcc
  have hD : ∀ᵐ x ∂volume.restrict (uIcc a b),
      HasDerivAt (fun y => f y - P y) 0 x := by
    filter_upwards [hd, ae_restrict_of_ae hh.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_uIcc] with x hx hPx hxab
    simpa only [P, sub_self] using hx.sub (hPx hxab a left_mem_uIcc)
  have heq := endpoints_equal_of_ae_deriv_zero (hf.fun_sub hP) hD
  dsimp only [P] at heq
  simp only [intervalIntegral.integral_same, sub_zero] at heq
  linarith

/-- AC supplies differentiability almost everywhere, including the conversion
from within-interval differentiability away from its two null endpoints. -/
theorem ac_ae_hasDerivAt {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt f (deriv f x) x := by
  rw [ae_restrict_iff' measurableSet_uIcc]
  have hda := hf.boundedVariationOn.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem
  have hna : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
  have hnb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff]
  filter_upwards [hda, hna, hnb] with x hx hxa hxb
  intro hxab
  have hwithin := hx hxab
  have hn : uIcc a b ∈ 𝓝 x := by
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab] at hxab ⊢
      exact Icc_mem_nhds (lt_of_le_of_ne hxab.1 (Ne.symm hxa))
        (lt_of_le_of_ne hxab.2 hxb)
    · rw [uIcc_of_ge hba] at hxab ⊢
      exact Icc_mem_nhds (lt_of_le_of_ne hxab.1 (Ne.symm hxb))
        (lt_of_le_of_ne hxab.2 hxa)
  exact (hwithin.differentiableAt hn).hasDerivAt

/-- The source-facing local AC primitive adapter.  In the finite-action
application, integrability of the actual second derivative comes from the
separately proved weighted Cauchy--Schwarz estimate. -/
theorem integral_deriv_eq_sub_of_ac {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : IntervalIntegrable (deriv f) volume a b) :
    (∫ x in a..b, deriv f x) = f b - f a :=
  integral_eq_sub_of_ac_hasDeriv_ae hf hd (ac_ae_hasDerivAt hf)

end UV.AbsoluteContinuity

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the AC primitive audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.AbsoluteContinuity.congr_on,
    `UV.AbsoluteContinuity.volume_unordered_half_open,
    `UV.AbsoluteContinuity.integrable_primitive_absoluteContinuous,
    `UV.AbsoluteContinuity.interval_primitive_absoluteContinuous,
    `UV.AbsoluteContinuity.endpoints_equal_of_ae_deriv_zero,
    `UV.AbsoluteContinuity.integral_eq_sub_of_ac_hasDeriv_ae,
    `UV.AbsoluteContinuity.ac_ae_hasDerivAt,
    `UV.AbsoluteContinuity.integral_deriv_eq_sub_of_ac]
  for name in roots do
    unless env.contains name do throwError "Missing AC primitive theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.AbsoluteContinuity).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionAbsoluteContinuity"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved AC primitive axiom {name}"
  Lean.logInfo m!"AC primitive roots: {roots.size}"
  Lean.logInfo m!"AC primitive namespace declarations: {names.length}"
  Lean.logInfo m!"AC primitive transitive axioms: {state.axioms.toList}"
