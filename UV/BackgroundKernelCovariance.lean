import UV.UnboundedSourceTransport
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Background-only functional calculus and the invariant quadratic action.
The functional calculus may be unbounded: its operator domains are actual
partial-linear-map domains and are transported by the unitary map. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace UV

/-- The nilpotent-parameter BRST substitution leaves every function of the
inert background unchanged.  No differentiability or polynomial restriction
is imposed on the background functional calculus. -/
theorem background_functional_BRST_inert
    {R V W Y : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    (background : V →ₗ[R] W) (functionalCalculus : W → Y)
    (field variation : V) (hbackground : background variation = 0) (θ : R) :
    functionalCalculus (background (field + θ • variation)) =
      functionalCalculus (background field) := by
  rw [map_add, map_smul, hbackground, smul_zero, add_zero]

/-- In particular every linear coefficient extractor gives zero variation
of the kernel.  R can be the actual coefficient/Grassmann scalar algebra. -/
theorem background_kernel_BRST_coefficient_zero
    {R V W Y Z : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] [AddCommGroup Y] [AddCommGroup Z]
    (background : V →ₗ[R] W) (functionalCalculus : W → Y)
    (coefficient : Y →+ Z) (field variation : V)
    (hbackground : background variation = 0) (θ : R) :
    coefficient (functionalCalculus (background (field + θ • variation)) -
      functionalCalculus (background field)) = 0 := by
  rw [background_functional_BRST_inert background functionalCalculus field variation hbackground,
    sub_self, map_zero]

theorem background_kernel_directional_derivative_zero
    {V W Y : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (background : V →ₗ[ℝ] W) (functionalCalculus : W → Y)
    (field variation : V) (hbackground : background variation = 0) (t : ℝ) :
    HasDerivAt (fun θ : ℝ => functionalCalculus (background (field + θ • variation))) 0 t := by
  have he : (fun θ : ℝ => functionalCalculus (background (field + θ • variation))) =
      fun _ => functionalCalculus (background field) := by
    funext θ
    exact background_functional_BRST_inert background functionalCalculus field variation hbackground θ
  rw [he]
  exact hasDerivAt_const t _

theorem covariant_unbounded_action_pairing
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : H ≃ₗᵢ[ℂ] E) (T : E →ₗ.[ℂ] E)
    (F : (sourceUnitaryConjugate U T).domain) :
    ⟪(F : H), sourceUnitaryConjugate U T F⟫_ℂ =
      ⟪U (F : H), T (sourceUnitaryDomainMap U T F)⟫_ℂ := by
  rw [← U.inner_map_map, sourceUnitaryConjugate_apply, U.apply_symm_apply]

/-- The quarter-normalized covariant H action is invariant after the full
operator and its domain are transformed, for an arbitrary measure space.
Lorentz/colour labels may be included in X. -/
theorem covariant_unbounded_H_action
    {X H E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure X) (U : H ≃ₗᵢ[ℂ] E) (T : E →ₗ.[ℂ] E)
    (F : X → (sourceUnitaryConjugate U T).domain) :
    (1 / 4 : ℂ) * (∫ x, ⟪(F x : H), sourceUnitaryConjugate U T (F x)⟫_ℂ ∂μ) =
      (1 / 4 : ℂ) * (∫ x, ⟪U (F x : H), T (sourceUnitaryDomainMap U T (F x))⟫_ℂ ∂μ) := by
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => covariant_unbounded_action_pairing U T (F x))

theorem covariant_unbounded_H_action_integrable_iff
    {X H E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (μ : Measure X) (U : H ≃ₗᵢ[ℂ] E) (T : E →ₗ.[ℂ] E)
    (F : X → (sourceUnitaryConjugate U T).domain) :
    Integrable (fun x => ⟪(F x : H), sourceUnitaryConjugate U T (F x)⟫_ℂ) μ ↔
      Integrable (fun x => ⟪U (F x : H), T (sourceUnitaryDomainMap U T (F x))⟫_ℂ) μ := by
  apply integrable_congr
  exact Filter.Eventually.of_forall (fun x => covariant_unbounded_action_pairing U T (F x))

end UV
