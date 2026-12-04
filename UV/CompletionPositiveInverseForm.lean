import UV.CompletionWeightedRadialEnergy
import Lean.Util.CollectAxioms

/-! The actual closed form of a compact positive inverse, over the reals.

The form coordinate is constructed from the Hilbert coefficients. Its
weak operator is proved equal to the inverse on its actual range. The
separate core-closure criterion makes explicit what is still needed
to identify an original differential test form with this closed form.
-/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace ENNReal

namespace UV.PositiveInverseForm

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def formGraph (b : HilbertBasis ι ℝ E) (e : ι → ℝ) : Submodule ℝ (E × E) where
  carrier := {p | ∀ i, ⟪b i, p.2⟫_ℝ = sqrt ((e i)⁻¹) * ⟪b i, p.1⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    change ⟪b i, x.2 + y.2⟫_ℝ = _ * ⟪b i, x.1 + y.1⟫_ℝ
    rw [inner_add_right, inner_add_right, hx i, hy i, mul_add]
  smul_mem' := by
    intro r x hx i
    change ⟪b i, r • x.2⟫_ℝ = _ * ⟪b i, r • x.1⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_right, hx i]
    ring

theorem formGraph_closed (b : HilbertBasis ι ℝ E) (e : ι → ℝ) :
    IsClosed (formGraph b e : Set (E × E)) := by
  change IsClosed {p : E × E | ∀ i,
    ⟪b i, p.2⟫_ℝ = sqrt ((e i)⁻¹) * ⟪b i, p.1⟫_ℝ}
  rw [show {p : E × E | ∀ i,
      ⟪b i, p.2⟫_ℝ = sqrt ((e i)⁻¹) * ⟪b i, p.1⟫_ℝ} =
      ⋂ i, {p | ⟪b i, p.2⟫_ℝ = sqrt ((e i)⁻¹) * ⟪b i, p.1⟫_ℝ}
    from Set.setOf_forall _]
  exact isClosed_iInter fun i => isClosed_eq (continuous_const.inner continuous_snd)
    (continuous_const.mul (continuous_const.inner continuous_fst))

theorem form_coordinate_unique (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    {u v w : E} (hv : (u, v) ∈ formGraph b e) (hw : (u, w) ∈ formGraph b e) :
    v = w := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simpa only [b.repr_apply_apply] using (hv i).trans (hw i).symm

theorem eigenvector_form_pair (b : HilbertBasis ι ℝ E) (e : ι → ℝ) (i : ι) :
    (b i, sqrt ((e i)⁻¹) • b i) ∈ formGraph b e := by
  classical
  intro k
  change ⟪b k, sqrt ((e i)⁻¹) • b i⟫_ℝ = _
  rw [real_inner_smul_right]
  by_cases hk : k = i
  · subst k
    rfl
  · simp [(orthonormal_iff_ite.mp b.orthonormal) k i, hk]

theorem form_lift_of_energy (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) {u : E} {a : ℝ}
    (henergy : HasSum (fun i => (e i)⁻¹ * ⟪b i, u⟫_ℝ ^ 2) a) :
    ∃ w : E, (u, w) ∈ formGraph b e ∧ ‖w‖ ^ 2 = a := by
  let coefficients := fun i => sqrt ((e i)⁻¹) * ⟪b i, u⟫_ℝ
  have hsq (i : ι) : ‖coefficients i‖ ^ 2 = (e i)⁻¹ * ⟪b i, u⟫_ℝ ^ 2 := by
    simp only [coefficients, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (inv_nonneg.mpr (he i))]
  have hm : Memℓp coefficients 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hsq] using henergy.summable
  let A : lp (fun _ : ι => ℝ) 2 := ⟨coefficients, hm⟩
  refine ⟨b.repr.symm A, ?_, ?_⟩
  · intro i
    change ⟪b i, b.repr.symm A⟫_ℝ = coefficients i
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
  · rw [b.repr.symm.norm_map]
    have hz := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) A
    refine Eq.trans ?_ henergy.tsum_eq
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      show ∀ i, ‖A i‖ ^ 2 = (e i)⁻¹ * ⟪b i, u⟫_ℝ ^ 2 from hsq] using hz

theorem inverse_coordinate (G : E →L[ℝ] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (he : ∀ i, e i ≠ 0) (hEig : ∀ i, G (b i) = e i • b i)
    (u : (UV.ExpandedRadialOperator.inverseOperator G hG).domain) (i : ι) :
    ⟪b i, UV.ExpandedRadialOperator.inverseOperator G hG u⟫_ℝ =
      (e i)⁻¹ * ⟪b i, (u : E)⟫_ℝ := by
  have hs := hS (b i) (UV.ExpandedRadialOperator.inverseOperator G hG u)
  change ⟪G (b i), UV.ExpandedRadialOperator.inverseOperator G hG u⟫_ℝ =
    ⟪b i, G (UV.ExpandedRadialOperator.inverseOperator G hG u)⟫_ℝ at hs
  rw [hEig i, real_inner_smul_left, UV.ExpandedRadialOperator.green_inverse] at hs
  calc
    _ = ⟪b i, (u : E)⟫_ℝ / e i :=
      (eq_div_iff (he i)).mpr ((mul_comm _ _).trans hs)
    _ = _ := by ring

theorem inverse_spectral_energy (G : E →L[ℝ] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (he : ∀ i, e i ≠ 0) (hEig : ∀ i, G (b i) = e i • b i)
    (u : (UV.ExpandedRadialOperator.inverseOperator G hG).domain) :
    HasSum (fun i => (e i)⁻¹ * ⟪b i, (u : E)⟫_ℝ ^ 2)
      ⟪UV.ExpandedRadialOperator.inverseOperator G hG u, (u : E)⟫_ℝ := by
  convert b.hasSum_inner_mul_inner
    (UV.ExpandedRadialOperator.inverseOperator G hG u) (u : E) using 1
  funext i
  rw [← real_inner_comm (UV.ExpandedRadialOperator.inverseOperator G hG u) (b i),
    inverse_coordinate G hG hS b e he hEig u i]
  ring

theorem inverse_form_lift (G : E →L[ℝ] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (he : ∀ i, 0 < e i) (hEig : ∀ i, G (b i) = e i • b i)
    (u : (UV.ExpandedRadialOperator.inverseOperator G hG).domain) :
    ∃ w : E, ((u : E), w) ∈ formGraph b e ∧
      ‖w‖ ^ 2 = ⟪UV.ExpandedRadialOperator.inverseOperator G hG u, (u : E)⟫_ℝ :=
  form_lift_of_energy b e (fun i => (he i).le)
    (inverse_spectral_energy G hG hS b e (fun i => (he i).ne') hEig u)

/-- This is the representation theorem for the constructed form. The
universal test is over its entire closed domain, not merely a core. -/
theorem green_weak_iff (G : E →L[ℝ] E) (hG : Function.Injective G)
    (hS : G.toLinearMap.IsSymmetric) (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (he : ∀ i, 0 < e i) (hEig : ∀ i, G (b i) = e i • b i) (u f : E) :
    (∃ w : E, (u, w) ∈ formGraph b e ∧
      ∀ x z : E, (x, z) ∈ formGraph b e → ⟪w, z⟫_ℝ = ⟪f, x⟫_ℝ) ↔
      u = G f := by
  have hcoord (i : ι) : ⟪b i, G f⟫_ℝ = e i * ⟪b i, f⟫_ℝ := by
    have hs := hS (b i) f
    change ⟪G (b i), f⟫_ℝ = ⟪b i, G f⟫_ℝ at hs
    simpa only [hEig i, real_inner_smul_left] using hs.symm
  constructor
  · rintro ⟨w, hw, hweak⟩
    apply b.repr.injective
    apply lp.ext
    funext i
    have ht := hweak _ _ (eigenvector_form_pair b e i)
    rw [real_inner_smul_right, ← real_inner_comm w (b i), hw i,
      ← real_inner_comm f (b i), ← mul_assoc,
      mul_self_sqrt (inv_nonneg.mpr (he i).le)] at ht
    simp only [b.repr_apply_apply]
    rw [hcoord, ← ht, ← mul_assoc, mul_inv_cancel₀ (he i).ne', one_mul]
  · rintro rfl
    let v := UV.ExpandedRadialOperator.rangeVector G f
    obtain ⟨w, hw, _⟩ := inverse_form_lift G hG hS b e he hEig v
    refine ⟨w, hw, ?_⟩
    intro x z hz
    rw [← b.tsum_inner_mul_inner w z, ← b.tsum_inner_mul_inner f x]
    apply tsum_congr
    intro i
    rw [← real_inner_comm w (b i), ← real_inner_comm f (b i), hw i, hz i]
    change sqrt ((e i)⁻¹) * ⟪b i, G f⟫_ℝ *
      (sqrt ((e i)⁻¹) * ⟪b i, x⟫_ℝ) = _
    rw [hcoord]
    have hs := Real.sq_sqrt (inv_nonneg.mpr (he i).le)
    calc
      _ = (sqrt ((e i)⁻¹)) ^ 2 * e i * (⟪b i, f⟫_ℝ * ⟪b i, x⟫_ℝ) := by ring
      _ = _ := by rw [hs, inv_mul_cancel₀ (he i).ne', one_mul]

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Original test pairs, before closure. -/
def testPairs (b : HilbertBasis ι ℝ E) (e : ι → ℝ) (T : F →ₗ[ℝ] E) :
    Submodule ℝ (E × E) where
  carrier := {p | p ∈ formGraph b e ∧ p.1 ∈ LinearMap.range T}
  zero_mem' := ⟨(formGraph b e).zero_mem, (LinearMap.range T).zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx, hxt⟩ ⟨hy, hyt⟩
    exact ⟨(formGraph b e).add_mem hx hy, (LinearMap.range T).add_mem hxt hyt⟩
  smul_mem' := by
    rintro r x ⟨hx, hxt⟩
    exact ⟨(formGraph b e).smul_mem r hx, (LinearMap.range T).smul_mem r hxt⟩

theorem test_closure_le_form (b : HilbertBasis ι ℝ E) (e : ι → ℝ) (T : F →ₗ[ℝ] E) :
    (testPairs b e T).topologicalClosure ≤ formGraph b e :=
  (testPairs b e T).topologicalClosure_minimal (fun _ h => h.1) (formGraph_closed b e)

/-- A zero limit in the original Hilbert norm cannot carry a nonzero
limit form coordinate. This establishes closability before core density. -/
theorem original_test_form_closable (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (T : F →ₗ[ℝ] E) {w : E}
    (hw : ((0 : E), w) ∈ (testPairs b e T).topologicalClosure) : w = 0 :=
  form_coordinate_unique b e (test_closure_le_form b e T hw) (formGraph b e).zero_mem

/-- A concrete approximation of each eigenvector in the form norm is
sufficient to identify the whole closed form with the original core. -/
theorem form_core_of_eigenvectors (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (T : F →ₗ[ℝ] E)
    (h : ∀ i, (b i, sqrt ((e i)⁻¹) • b i) ∈ (testPairs b e T).topologicalClosure) :
    (testPairs b e T).topologicalClosure = formGraph b e := by
  let S := (testPairs b e T).topologicalClosure
  apply le_antisymm (test_closure_le_form b e T)
  rintro ⟨x, y⟩ hxy
  have hsum := (b.hasSum_repr x).prodMk (b.hasSum_repr y)
  have hS : IsClosed (S : Set (E × E)) := Submodule.isClosed_topologicalClosure _
  apply hS.mem_of_tendsto hsum
  refine Eventually.of_forall fun s => S.sum_mem fun i _ => ?_
  have hi : b.repr y i = sqrt ((e i)⁻¹) * b.repr x i := by
    simp only [b.repr_apply_apply]
    exact hxy i
  have hm := S.smul_mem (b.repr x i) (h i)
  convert hm using 1
  ext1
  · rfl
  · change b.repr y i • b i = b.repr x i • sqrt ((e i)⁻¹) • b i
    rw [hi, smul_smul, mul_comm]

end UV.PositiveInverseForm

namespace UV.WeightedRadial

open UV.CollarEigenmode (RealRadialL2)
open UV.ExpandedRadialOperator (radialTests)

/-- The literal smooth weighted energy has a coordinate in the actual
closed inverse form. No Friedrichs core identity is assumed here. -/
theorem weighted_test_form_lift {ι : Type*} (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hEig : ∀ i, weightedGreenOperator f hf hpos hc hB hbound (b i) = e i • b i)
    (ψ : radialTests) :
    ∃ w : RealRadialL2,
      (weightedTestEmbedding f hf ψ, w) ∈ UV.PositiveInverseForm.formGraph b e ∧
      ‖w‖ ^ 2 = weightedEnergy f c ψ := by
  have he (i : ι) : 0 < e i := weightedGreen_eigenvalue_pos f hf hf1 hpos hc hB hbound
    hTip (b.orthonormal.ne_zero i) (hEig i)
  have hu := weightedRadialOperator_test_mem f hf hf1 hpos hc hB hbound ψ
  obtain ⟨w, hw, hnorm⟩ := UV.PositiveInverseForm.inverse_form_lift
    (weightedGreenOperator f hf hpos hc hB hbound)
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound)
    (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2 b e he hEig
    ⟨weightedTestEmbedding f hf ψ, hu⟩
  refine ⟨w, hw, hnorm.trans ?_⟩
  exact weightedRadialOperator_test_energy f hf hf1 hpos hc hB hbound ψ

theorem weighted_closed_form_representation {ι : Type*} (f : ℝ → ℝ) (hf : Continuous f)
    (hf1 : ContDiffOn ℝ 1 f (Ioo (0 : ℝ) 1))
    (hpos : ∀ r : ℝ, 0 < r → 0 < f r) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hbound : ∀ r ∈ Ioc (0 : ℝ) 1, f r ≤ B)
    (hTip : Tendsto (profileClock f) (𝓝[>] (0 : ℝ)) atTop)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (hEig : ∀ i, weightedGreenOperator f hf hpos hc hB hbound (b i) = e i • b i)
    (u g : RealRadialL2) :
    (∃ w : RealRadialL2, (u, w) ∈ UV.PositiveInverseForm.formGraph b e ∧
      ∀ x z : RealRadialL2, (x, z) ∈ UV.PositiveInverseForm.formGraph b e →
        ⟪w, z⟫_ℝ = ⟪g, x⟫_ℝ) ↔
      u = weightedGreenOperator f hf hpos hc hB hbound g := by
  apply UV.PositiveInverseForm.green_weak_iff _
    (weightedGreenOperator_injective f hf hf1 hpos hc hB hbound)
    (weightedGreenOperator_compact_symmetric f hf hpos hc hB hbound).2 b e
    (fun i => weightedGreen_eigenvalue_pos f hf hf1 hpos hc hB hbound
      hTip (b.orthonormal.ne_zero i) (hEig i)) hEig

end UV.WeightedRadial

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Positive inverse form audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.PositiveInverseForm.formGraph_closed,
    `UV.PositiveInverseForm.form_coordinate_unique,
    `UV.PositiveInverseForm.eigenvector_form_pair,
    `UV.PositiveInverseForm.form_lift_of_energy,
    `UV.PositiveInverseForm.inverse_coordinate,
    `UV.PositiveInverseForm.inverse_spectral_energy,
    `UV.PositiveInverseForm.inverse_form_lift,
    `UV.PositiveInverseForm.green_weak_iff,
    `UV.PositiveInverseForm.test_closure_le_form,
    `UV.PositiveInverseForm.original_test_form_closable,
    `UV.PositiveInverseForm.form_core_of_eigenvectors,
    `UV.WeightedRadial.weighted_test_form_lift,
    `UV.WeightedRadial.weighted_closed_form_representation]
  for name in roots do
    unless env.contains name do throwError "Missing positive inverse form root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved positive inverse form axiom {dependency}"
  Lean.logInfo m!"Positive inverse form roots passed: {roots.size}"
  Lean.logInfo m!"Positive inverse form namespace audit passed: {names.length}"
  Lean.logInfo m!"Positive inverse form transitive axioms: {state.axioms.toList}"
