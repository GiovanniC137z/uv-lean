import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite-dimensional operator integrability is equivalent to integrability
of every actual orthonormal-basis component.  The reverse implication uses
the exact finite rank-one expansion, with no assumed norm comparison. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace UV

theorem euclideanOperator_column_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    A = ∑ j, ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι) (EuclideanSpace.proj j) (A (EuclideanSpace.single j 1)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.sum_apply]
  change A x = ∑ j, x j • A (EuclideanSpace.single j 1)
  have hx : x = ∑ j, x j • EuclideanSpace.single j 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr x).symm
  calc
    A x = A (∑ j, x j • EuclideanSpace.single j 1) := congrArg A hx
    _ = _ := by simp only [map_sum, map_smul]

/-- Bochner integrability in the actual Euclidean operator norm is equivalent
to integrability of every matrix coefficient, in every finite dimension. -/
theorem euclideanOperator_integrable_iff_components
    {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {μ : Measure X} {f : X → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} :
    Integrable f μ ↔ ∀ i j, Integrable
      (fun x => (f x (EuclideanSpace.single j 1)) i) μ := by
  constructor
  · intro hf i j
    exact (hf.apply_continuousLinearMap (EuclideanSpace.single j 1)).eval_piLp i
  · intro hf
    have hcol (j : ι) : Integrable (fun x => f x (EuclideanSpace.single j 1)) μ :=
      integrable_piLp_iff.mpr (fun i => hf i j)
    have hsum := integrable_finset_sum Finset.univ (fun j _ =>
      (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι) (EuclideanSpace.proj j)).integrable_comp (hcol j))
    simpa only [← euclideanOperator_column_expansion] using hsum

end UV
