import UV.CompletionPositiveInverseForm
import Mathlib.Topology.Sequences
import Lean.Util.CollectAxioms

/-! Convergence of actual core vectors and their scalar energies implies
the required form-graph convergence at an eigenvector. The proof uses
the derived form coordinate of each original test and its exact cross
term. It does not assume that intermediate nonsmooth approximants are
already in the closed form domain.
-/

noncomputable section
open Set Filter Real
open scoped Topology InnerProductSpace

namespace UV.PositiveInverseForm

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [AddCommGroup F] [Module ℝ F]

def energyPairs (T : F →ₗ[ℝ] E) (Q : F → ℝ) : Set (E × ℝ) :=
  Set.range fun t => (T t, Q t)

theorem eigenvector_pair_mem_closure_of_energy (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (T : F →ₗ[ℝ] E) (Q : F → ℝ)
    (hLift : ∀ t, ∃ w : E, (T t, w) ∈ formGraph b e ∧ ‖w‖ ^ 2 = Q t)
    (i : ι) (he : 0 < e i)
    (hApprox : (b i, (e i)⁻¹) ∈ closure (energyPairs T Q)) :
    (b i, sqrt ((e i)⁻¹) • b i) ∈ (testPairs b e T).topologicalClosure := by
  classical
  obtain ⟨p, hp, hplim⟩ := mem_closure_iff_seq_limit.mp hApprox
  choose t ht using hp
  have hpeq : p = fun n => (T (t n), Q (t n)) := funext fun n => (ht n).symm
  rw [hpeq] at hplim
  have hX : Tendsto (fun n => T (t n)) atTop (𝓝 (b i)) := continuous_fst.continuousAt.tendsto.comp hplim
  have hQ : Tendsto (fun n => Q (t n)) atTop (𝓝 ((e i)⁻¹)) := continuous_snd.continuousAt.tendsto.comp hplim
  choose w hw hnorm using fun n => hLift (t n)
  let v := sqrt ((e i)⁻¹) • b i
  have hev : 0 ≤ (e i)⁻¹ := inv_nonneg.mpr he.le
  have hv : ‖v‖ ^ 2 = (e i)⁻¹ := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _), b.orthonormal.norm_eq_one i,
      mul_one, Real.sq_sqrt hev]
  have hcross (n : ℕ) : ⟪w n, v⟫_ℝ = (e i)⁻¹ * ⟪b i, T (t n)⟫_ℝ := by
    dsimp only [v]
    rw [real_inner_smul_right, ← real_inner_comm (w n) (b i), hw n i, ← mul_assoc,
      mul_self_sqrt hev]
  have hsq (n : ℕ) : ‖w n - v‖ ^ 2 =
      Q (t n) - (2 * (e i)⁻¹) * ⟪b i, T (t n)⟫_ℝ + (e i)⁻¹ := by
    rw [norm_sub_sq_real, hnorm, hv, hcross]
    ring
  have hC : Tendsto (fun n => ⟪b i, T (t n)⟫_ℝ) atTop (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun x : E => ⟪b i, x⟫_ℝ) := continuous_const.inner continuous_id
    simpa only [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow] using
      hc.continuousAt.tendsto.comp hX
  have hnormlim : Tendsto (fun n => ‖w n - v‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := (hQ.sub (hC.const_mul (2 * (e i)⁻¹))).add
      (tendsto_const_nhds (x := (e i)⁻¹))
    convert h using 1
    · exact funext hsq
    · congr 1
      ring
  have hW : Tendsto w atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hnormlim
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs
  apply (Submodule.isClosed_topologicalClosure (testPairs b e T)).mem_of_tendsto
    (hX.prodMk_nhds hW)
  exact Eventually.of_forall fun n => Submodule.le_topologicalClosure _
    (show (T (t n), w n) ∈ testPairs b e T from ⟨hw n, ⟨t n, rfl⟩⟩)

theorem form_core_of_energy_approximation (b : HilbertBasis ι ℝ E) (e : ι → ℝ)
    (he : ∀ i, 0 < e i) (T : F →ₗ[ℝ] E) (Q : F → ℝ)
    (hLift : ∀ t, ∃ w : E, (T t, w) ∈ formGraph b e ∧ ‖w‖ ^ 2 = Q t)
    (hApprox : ∀ i, (b i, (e i)⁻¹) ∈ closure (energyPairs T Q)) :
    (testPairs b e T).topologicalClosure = formGraph b e :=
  form_core_of_eigenvectors b e T fun i =>
    eigenvector_pair_mem_closure_of_energy b e T Q hLift i (he i) (hApprox i)

end UV.PositiveInverseForm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Form core energy criterion audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.PositiveInverseForm.eigenvector_pair_mem_closure_of_energy,
    `UV.PositiveInverseForm.form_core_of_energy_approximation]
  for name in roots do
    unless env.contains name do throwError "Missing form core energy criterion root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved form core energy criterion axiom {dependency}"
  Lean.logInfo m!"Form core energy criterion roots passed: {roots.size}"
  Lean.logInfo m!"Form core energy criterion namespace audit passed: {names.length}"
  Lean.logInfo m!"Form core energy criterion transitive axioms: {state.axioms.toList}"
