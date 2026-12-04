import Mathlib.Analysis.Distribution.FourierSchwartz
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-! A missing prerequisite for the spatial Landau transform: the actual
Fourier integral preserves the full complex L² Gram form on Schwartz
functions in any finite-dimensional Euclidean space. The Fourier convention
here is mathlib's cycles convention, `exp (-2π i ⟪x, ξ⟫)` with Lebesgue
measure on both sides.

This file does not assert the full magnetic operator or heat-kernel
identification. Extending this map to all of L² requires density and
surjectivity; assembling the magnetic transform also requires the product
and graph-domain identifications recorded in the accompanying source review.
-/

noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter
open scoped FourierTransform ComplexConjugate InnerProductSpace

namespace UV.RootMagneticPlancherel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Conjugation exchanges the forward and inverse Fourier integrals. -/
theorem fourier_conj_eq_conj_inverse (f : V → ℂ) (ξ : V) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕⁻ f ξ) := by
  rw [Real.fourierIntegral_eq', Real.fourierIntegralInv_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

/-- Parseval's full complex pairing, obtained from Fourier Fubini and
inversion rather than from a hypothesized Hilbert-space transform. -/
theorem schwartz_fourier_pairing (f g : 𝓢(V, ℂ)) :
    (∫ ξ, conj (𝓕 f ξ) * 𝓕 g ξ) = ∫ x, conj (f x) * g x := by
  let F := SchwartzMap.fourierTransformCLE ℂ f
  have hF : Integrable (𝓕 f) := F.integrable
  have hInv : (𝓕⁻ (𝓕 f) : V → ℂ) = f :=
    f.continuous.fourier_inversion f.integrable hF
  have hBack (x : V) : 𝓕 (fun ξ => conj (𝓕 f ξ)) x = conj (f x) := by
    rw [fourier_conj_eq_conj_inverse, hInv]
  have hConj : Integrable (fun ξ => conj (𝓕 f ξ)) := by
    apply hF.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun ξ => by simp)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner g.integrable hConj
  rw [flip_innerₗ] at h
  change (∫ ξ, 𝓕 g ξ * conj (𝓕 f ξ)) =
    ∫ x, g x * 𝓕 (fun ξ => conj (𝓕 f ξ)) x at h
  simpa only [hBack, mul_comm] using h

/-- Plancherel's squared norm for arbitrary complex Schwartz functions. -/
theorem schwartz_fourier_square_integral (f : 𝓢(V, ℂ)) :
    (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have h := schwartz_fourier_pairing f f
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

private theorem schwartz_l2_inner (f g : 𝓢(V, ℂ)) :
    ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = ∫ x, conj (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm]

/-- The Schwartz Fourier equivalence preserves the actual Lebesgue L²
inner product, not only a formal coefficient-space norm. -/
theorem schwartz_fourier_l2_gram (f g : 𝓢(V, ℂ)) :
    ⟪(SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume,
      (SchwartzMap.fourierTransformCLE ℂ g).toLp 2 volume⟫_ℂ =
    ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  rw [schwartz_l2_inner, schwartz_l2_inner]
  exact schwartz_fourier_pairing f g

/-- Norm preservation on the concrete Schwartz subspace of Lebesgue L². -/
theorem schwartz_fourier_l2_norm (f : 𝓢(V, ℂ)) :
    ‖(SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume‖ =
      ‖f.toLp 2 volume‖ := by
  have h := congrArg Complex.re (schwartz_fourier_l2_gram f f)
  change RCLike.re ⟪(SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume,
      (SchwartzMap.fourierTransformCLE ℂ f).toLp 2 volume⟫_ℂ =
    RCLike.re ⟪f.toLp 2 volume, f.toLp 2 volume⟫_ℂ at h
  simp only [inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end UV.RootMagneticPlancherel

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the Schwartz Plancherel proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticPlancherel.fourier_conj_eq_conj_inverse,
    `UV.RootMagneticPlancherel.schwartz_fourier_pairing,
    `UV.RootMagneticPlancherel.schwartz_fourier_square_integral,
    `UV.RootMagneticPlancherel.schwartz_fourier_l2_gram,
    `UV.RootMagneticPlancherel.schwartz_fourier_l2_norm
  ]
  for name in roots do
    unless env.contains name do throwError "Missing Schwartz Plancherel theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticPlancherel).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticPlancherel"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved Schwartz Plancherel axiom {name}"
  Lean.logInfo m!"Schwartz Plancherel public roots: {roots.size}"
  Lean.logInfo m!"Schwartz Plancherel compiled declarations: {names.length}"
  Lean.logInfo m!"Schwartz Plancherel transitive axioms: {state.axioms.toList}"
