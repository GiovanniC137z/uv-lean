import UV.ExpandedRadialOperatorComplexKernel
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
The actual complex Green operator has a positive square root. Inverting
that square root on its actual range constructs the closed form
derivative. Its graph is complete, and the form represents the actual
unbounded radial operator. Identifying compactly supported smooth tests
as its form core is a separate approximation theorem.
-/

noncomputable section

open Set
open UV.CollarEigenmode
open scoped InnerProductSpace Topology

namespace UV.ExpandedRadialOperator

def greenSquareRoot {c : ℝ} (hc : 0 < c) : ComplexRadialL2 →L[ℂ] ComplexRadialL2 :=
  CFC.sqrt (complexGreen hc)

theorem greenSquareRoot_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ greenSquareRoot hc :=
  CFC.sqrt_nonneg _

theorem greenSquareRoot_sq {c : ℝ} (hc : 0 < c) :
    greenSquareRoot hc * greenSquareRoot hc = complexGreen hc :=
  CFC.sqrt_mul_sqrt_self _ ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (complexGreen_isPositive hc))

theorem greenSquareRoot_sq_apply {c : ℝ} (hc : 0 < c) (f : ComplexRadialL2) :
    greenSquareRoot hc (greenSquareRoot hc f) = complexGreen hc f :=
  congrArg (fun T : ComplexRadialL2 →L[ℂ] ComplexRadialL2 => T f) (greenSquareRoot_sq hc)

theorem greenSquareRoot_injective {c : ℝ} (hc : 0 < c) :
    Function.Injective (greenSquareRoot hc) := by
  intro f g h
  apply complexGreen_injective hc
  rw [← greenSquareRoot_sq_apply, ← greenSquareRoot_sq_apply, h]

theorem greenSquareRoot_symmetric {c : ℝ} (hc : 0 < c) :
    (greenSquareRoot hc).toLinearMap.IsSymmetric :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (greenSquareRoot_nonneg hc)).toLinearMap.1

/-- The closed square root of the unbounded operator, constructed by
inverting the bounded positive square root on its exact range. -/
def radialFormDerivative {c : ℝ} (hc : 0 < c) : ComplexRadialL2 →ₗ.[ℂ] ComplexRadialL2 :=
  inverseOperator (greenSquareRoot hc) (greenSquareRoot_injective hc)

theorem greenSquareRoot_formDerivative {c : ℝ} (hc : 0 < c)
    (u : (radialFormDerivative hc).domain) :
    greenSquareRoot hc (radialFormDerivative hc u) = u :=
  green_inverse _ (greenSquareRoot_injective hc) u

theorem radialFormDerivative_dense_domain {c : ℝ} (hc : 0 < c) :
    Dense ((radialFormDerivative hc).domain : Set ComplexRadialL2) :=
  inverse_domain_dense _ (greenSquareRoot_injective hc) (greenSquareRoot_symmetric hc)

theorem radialFormDerivative_selfAdjoint {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (radialFormDerivative hc) :=
  inverse_selfAdjoint _ (greenSquareRoot_injective hc) (greenSquareRoot_symmetric hc)

theorem radialFormDerivative_closed {c : ℝ} (hc : 0 < c) :
    (radialFormDerivative hc).IsClosed := (radialFormDerivative_selfAdjoint hc).isClosed

theorem radialForm_graph_complete {c : ℝ} (hc : 0 < c) :
    IsComplete ((radialFormDerivative hc).graph : Set (ComplexRadialL2 × ComplexRadialL2)) :=
  (radialFormDerivative_closed hc).isComplete

theorem radialOperator_mem_form_domain {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) :
    (u : ComplexRadialL2) ∈ (radialFormDerivative hc).domain := by
  refine ⟨greenSquareRoot hc (complexRadialOperator hc u), ?_⟩
  exact (greenSquareRoot_sq_apply hc _).trans (complexGreen_radialOperator hc u)

def radialOperator_formVector {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) : (radialFormDerivative hc).domain :=
  ⟨u, radialOperator_mem_form_domain hc u⟩

theorem radialFormDerivative_operator {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) :
    radialFormDerivative hc (radialOperator_formVector hc u) =
      greenSquareRoot hc (complexRadialOperator hc u) := by
  apply greenSquareRoot_injective hc
  rw [greenSquareRoot_formDerivative, greenSquareRoot_sq_apply, complexGreen_radialOperator]
  rfl

/-- The sesquilinear form with its actual domain. -/
def radialForm {c : ℝ} (hc : 0 < c)
    (u v : (radialFormDerivative hc).domain) : ℂ :=
  ⟪radialFormDerivative hc u, radialFormDerivative hc v⟫_ℂ

theorem radialForm_nonneg {c : ℝ} (hc : 0 < c)
    (u : (radialFormDerivative hc).domain) : 0 ≤ (radialForm hc u u).re := by
  exact inner_self_nonneg (𝕜 := ℂ) (x := radialFormDerivative hc u)

/-- Representation identity for every operator-domain vector against
every form-domain vector. -/
theorem radialForm_represents_operator {c : ℝ} (hc : 0 < c)
    (u : (complexRadialOperator hc).domain) (v : (radialFormDerivative hc).domain) :
    radialForm hc (radialOperator_formVector hc u) v =
      ⟪complexRadialOperator hc u, (v : ComplexRadialL2)⟫_ℂ := by
  unfold radialForm
  rw [radialFormDerivative_operator]
  have h := greenSquareRoot_symmetric hc (complexRadialOperator hc u)
    (radialFormDerivative hc v)
  change ⟪greenSquareRoot hc (complexRadialOperator hc u), radialFormDerivative hc v⟫_ℂ =
    ⟪complexRadialOperator hc u, greenSquareRoot hc (radialFormDerivative hc v)⟫_ℂ at h
  rw [greenSquareRoot_formDerivative] at h
  exact h

/-- Conversely, any form-domain vector with an L² representing vector
lies in the exact operator domain, and its operator image is that vector. -/
theorem radialForm_representation_converse {c : ℝ} (hc : 0 < c)
    (u : (radialFormDerivative hc).domain) (f : ComplexRadialL2)
    (h : ∀ v : (radialFormDerivative hc).domain,
      radialForm hc u v = ⟪f, (v : ComplexRadialL2)⟫_ℂ) :
    ∃ hu : (u : ComplexRadialL2) ∈ (complexRadialOperator hc).domain,
      complexRadialOperator hc ⟨u, hu⟩ = f := by
  have hB : radialFormDerivative hc u = greenSquareRoot hc f := by
    apply ext_inner_right ℂ
    intro w
    have he := h (rangeVector (greenSquareRoot hc) w)
    change ⟪radialFormDerivative hc u,
      inverseOperator (greenSquareRoot hc) (greenSquareRoot_injective hc)
        (rangeVector (greenSquareRoot hc) w)⟫_ℂ = ⟪f, greenSquareRoot hc w⟫_ℂ at he
    rw [inverse_green] at he
    exact he.trans (greenSquareRoot_symmetric hc f w).symm
  have hG : complexGreen hc f = u := by
    rw [← greenSquareRoot_sq_apply, ← hB, greenSquareRoot_formDerivative]
  refine ⟨⟨f, hG⟩, ?_⟩
  apply complexGreen_injective hc
  rw [complexGreen_radialOperator]
  exact hG.symm

end UV.ExpandedRadialOperator
