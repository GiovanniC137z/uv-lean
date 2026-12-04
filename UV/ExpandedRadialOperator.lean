import UV.ExpandedRadialOperatorInverse
import UV.ContinueCollarGreenInverse
import UV.ContinueCollarGreenBasis

/-!
The singular radial Green kernel determines a genuine densely defined,
closed, self-adjoint operator.  Its domain is the actual range of the
integral operator, and on smooth compactly supported tests it equals the
displayed singular differential expression.  The construction also gives
the Dirichlet endpoint traces and a complete eigenbasis.

This file does not identify the resulting operator with a Friedrichs
form closure; that requires a separate form-domain argument.
-/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace ContDiff

namespace UV.ExpandedRadialOperator

/-- The inverse of the concrete singular Green integral operator. -/
def radialOperator {c : ℝ} (hc : 0 < c) : RealRadialL2 →ₗ.[ℝ] RealRadialL2 :=
  inverseOperator (greenOperator hc) (greenOperator_injective hc)

theorem radialOperator_domain {c : ℝ} (hc : 0 < c) :
    (radialOperator hc).domain = LinearMap.range (greenOperator hc).toLinearMap := rfl

theorem radialOperator_dense_domain {c : ℝ} (hc : 0 < c) :
    Dense ((radialOperator hc).domain : Set RealRadialL2) :=
  inverse_domain_dense _ (greenOperator_injective hc) (greenOperator_symmetric hc)

theorem radialOperator_selfAdjoint {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (radialOperator hc) :=
  inverse_selfAdjoint _ (greenOperator_injective hc) (greenOperator_symmetric hc)

theorem radialOperator_closed {c : ℝ} (hc : 0 < c) :
    (radialOperator hc).IsClosed :=
  (radialOperator_selfAdjoint hc).isClosed

theorem radialOperator_surjective {c : ℝ} (hc : 0 < c) :
    Function.Surjective (radialOperator hc) :=
  inverse_surjective _ (greenOperator_injective hc)

theorem radialOperator_green {c : ℝ} (hc : 0 < c) (f : RealRadialL2) :
    radialOperator hc (rangeVector (greenOperator hc) f) = f :=
  inverse_green _ (greenOperator_injective hc) f

theorem green_radialOperator {c : ℝ} (hc : 0 < c)
    (u : (radialOperator hc).domain) :
    greenOperator hc (radialOperator hc u) = u :=
  green_inverse _ (greenOperator_injective hc) u

/-- The inverse is the existing compact integral operator, with both
inverse identities on the precise domains. -/
theorem radialOperator_compact_inverse {c : ℝ} (hc : 0 < c) :
    IsCompactOperator (greenOperator hc) ∧
      (∀ f, radialOperator hc (rangeVector (greenOperator hc) f) = f) ∧
      (∀ u : (radialOperator hc).domain, greenOperator hc (radialOperator hc u) = u) :=
  ⟨greenOperator_compact hc, radialOperator_green hc, green_radialOperator hc⟩

theorem radialOperator_test_mem {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    regularRadial u hu.continuous ∈ (radialOperator hc).domain := by
  exact ⟨regularRadial _ (testExpression_continuous c u hu hsupp),
    green_inverse_on_test hc u hu hsupp⟩

/-- On every smooth test supported inside the radial interval, this is
the actual differential operator `-u'' + (2/r² + 9c²/r⁸)u`. -/
theorem radialOperator_on_test {c : ℝ} (hc : 0 < c) (u : ℝ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ Ioo 0 1) :
    radialOperator hc ⟨regularRadial u hu.continuous,
      radialOperator_test_mem hc u hu hsupp⟩ =
      regularRadial (dirichletExpression c u) (testExpression_continuous c u hu hsupp) := by
  apply greenOperator_injective hc
  rw [green_radialOperator]
  exact (green_inverse_on_test hc u hu hsupp).symm

/-- Every domain vector has a continuous representative with both
Dirichlet traces.  The representative is constructed from its image. -/
theorem radialOperator_domain_trace {c : ℝ} (hc : 0 < c)
    (u : (radialOperator hc).domain) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v 0 = 0 ∧ v 1 = 0 ∧
      ∀ᵐ r ∂radialMeasure, (u : RealRadialL2) r = v r := by
  refine ⟨greenResponse c (radialOperator hc u),
    greenResponse_continuous hc _,
    (greenResponse_dirichlet c _).1, (greenResponse_dirichlet c _).2, ?_⟩
  have h := greenOperator_coe hc (radialOperator hc u)
  rw [green_radialOperator] at h
  exact h

/-- A full Hilbert eigenbasis lies in the actual unbounded operator
domain; its eigenvalues are the reciprocals of the Green eigenvalues. -/
theorem radialOperator_eigenbasis {c : ℝ} (hc : 0 < c) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      (∀ i, e i ≠ 0) ∧
      (∀ i, greenOperator hc (b i) = e i • b i) ∧
      ∀ i, ∃ h : b i ∈ (radialOperator hc).domain,
        radialOperator hc ⟨b i, h⟩ = (e i)⁻¹ • b i := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hc
  have hn (i : ι) : e i ≠ 0 :=
    eigenvalue_ne_zero _ (greenOperator_injective hc) (b.orthonormal.ne_zero i) (he i)
  refine ⟨ι, b, e, hn, he, ?_⟩
  intro i
  exact ⟨eigenvector_mem_domain _ (greenOperator_injective hc) (hn i) (he i),
    inverse_eigenvector _ (greenOperator_injective hc) (hn i) (he i) _⟩

end UV.ExpandedRadialOperator
