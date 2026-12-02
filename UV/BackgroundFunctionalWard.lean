import UV.FormalBRSTLog
import UV.LegendreBRST
import UV.ContinuumBVAction

/-! Background covariance through the actual exponential, expectation,
local logarithm and Legendre expression.  The measure covariance is the
intertwining law for the admitted expectation.  No background Ward identity
of Z, W or Γ is supplied as a premise. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace UV

variable {I A B : Type*} [Fintype I]
  [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
  {σA : GradingInvolution A} {σB : GradingInvolution B}

/-- The source pairing is invariant under the field representation and its
dual.  The matrix coefficients are even; no Grassmann factors are reordered. -/
theorem background_dual_source_pairing
    (D : GradedDerivative σA false) (T : I → I → ℚ) (J φ : I → A)
    (hJ : ∀ i, D.d (J i) = -(∑ j, T j i • J j))
    (hφ : ∀ i, D.d (φ i) = ∑ j, T i j • φ j) :
    D.d (sourcePairing J φ) = 0 := by
  simp only [sourcePairing, map_sum, D.leibniz, Bool.false_eq_true, ite_false,
    hJ, hφ, neg_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => T j i • (J j * φ i))]
  exact neg_add_cancel _

theorem completed_background_exponential_invariant
    [TopologicalSpace A] [T2Space A]
    (D : GradedDerivative σA false) (hD : Continuous D.d)
    {X : A} (hX : D.d X = 0)
    (hsum : Summable (formalExpCoefficient X)) :
    D.d (completedBRSTExp X) = 0 := by
  have hc : ∀ n, D.d (formalExpCoefficient X n) = 0 := by
    intro n
    rw [formalExpCoefficient, map_smul, gradedDerivative_power_of_zero D hX, smul_zero]
  have he := hsum.map_tsum D.d.toAddMonoidHom hD
  change D.d (∑' n, formalExpCoefficient X n) = ∑' n, D.d (formalExpCoefficient X n) at he
  simpa only [completedBRSTExp, hc, tsum_zero] using he

/-- An invariant complete action, dual source transformations and a
covariant measure imply the background partition identity on the admitted
common differentiation and summation domain. -/
theorem background_partition_ward
    [TopologicalSpace A] [T2Space A]
    (D : GradedDerivative σA false) (Db : GradedDerivative σB false)
    (E : A →ₗ[ℚ] B) (T : I → I → ℚ) (J φ : I → A) (S : A)
    (hS : D.d S = 0)
    (hJ : ∀ i, D.d (J i) = -(∑ j, T j i • J j))
    (hφ : ∀ i, D.d (φ i) = ∑ j, T i j • φ j)
    (hmeasure : ∀ x, Db.d (E x) = E (D.d x))
    (hD : Continuous D.d)
    (hsum : Summable (formalExpCoefficient (-S + sourcePairing J φ))) :
    Db.d (completedBRSTPartition E (-S + sourcePairing J φ)) = 0 := by
  have hX : D.d (-S + sourcePairing J φ) = 0 := by
    rw [map_add, map_neg, hS, background_dual_source_pairing D T J φ hJ hφ,
      neg_zero, add_zero]
  rw [completedBRSTPartition, hmeasure,
    completed_background_exponential_invariant D hD hX hsum, map_zero]

theorem background_connected_ward
    [TopologicalSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B] [Algebra ℂ B]
    (D : GradedDerivative σA false) (Db : GradedDerivative σB false)
    (E : A →ₗ[ℚ] B) (T : I → I → ℚ) (J φ : I → A) (S : A)
    (hS : D.d S = 0)
    (hJ : ∀ i, D.d (J i) = -(∑ j, T j i • J j))
    (hφ : ∀ i, D.d (φ i) = ∑ j, T i j • φ j)
    (hmeasure : ∀ x, Db.d (E x) = E (D.d x))
    (hD : Continuous D.d) (hDb : Continuous Db.d)
    (hscalar : ∀ z : ℂ, Db.d (algebraMap ℂ B z) = 0)
    (hsum : Summable (formalExpCoefficient (-S + sourcePairing J φ)))
    (c : ℂ)
    (hlog : Summable (localBodyLogTerm c
      (completedBRSTPartition E (-S + sourcePairing J φ)))) :
    Db.d (localBodyLog c (completedBRSTPartition E (-S + sourcePairing J φ))) = 0 := by
  exact local_body_log_ward Db hDb hscalar
    (background_partition_ward D Db E T J φ S hS hJ hφ hmeasure hD hsum) hlog

/-- Background covariance of the source-to-mean-field coordinate map
transports the connected identity through the actual Legendre expression.
The mean fields and their sources transform in the stated dual pair. -/
theorem background_legendre_ward
    [DecidableEq I]
    [TopologicalSpace A] [TopologicalSpace B]
    {ε : I → Bool} {W : A}
    (c : GradedLegendreChart I A B σA σB ε W)
    (D : GradedDerivative σA false) (Db : GradedDerivative σB false)
    (T : I → I → ℚ)
    (hW : D.d W = 0)
    (hmap : ∀ f, Db.d (c.pull f) = c.pull (D.d f))
    (hJ : ∀ i, Db.d (c.pull (c.source.coord (Sum.inl i))) =
      -(∑ j, T j i • c.pull (c.source.coord (Sum.inl j))))
    (hφ : ∀ i, Db.d (c.target.coord (Sum.inl i)) =
      ∑ j, T i j • c.target.coord (Sum.inl j)) :
    Db.d (gradedLegendreAction c) = 0 := by
  rw [gradedLegendreAction, map_sub,
    background_dual_source_pairing Db T _ _ hJ hφ, hmap, hW, map_zero, sub_self]

/-- The analogous continuum source-pairing step uses the admitted weak
integral and pointwise dual-variation cancellation. -/
theorem background_continuum_source_pairing
    {X : Type*} [MeasurableSpace X] [Algebra ℝ A]
    [TopologicalSpace A] [SeparatingDual ℝ A]
    (μ : Measure X) (D : GradedDerivative σA false)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (J φ : X → A)
    (hI : WeakIntegrable μ (fun x => J x * φ x))
    (hdual : ∀ x, D.d (J x) * φ x + J x * D.d (φ x) = 0) :
    D.d (continuumSourcePairing μ J φ) = 0 := by
  rw [continuumSourcePairing, weakIntegral_gradedDerivative μ D LD hLD hI]
  have he : (fun x => D.d (J x * φ x)) = fun _ => (0 : A) := by
    funext x
    simpa only [D.leibniz, Bool.false_eq_true, ite_false] using hdual x
  rw [he, weakIntegral_zero]

end UV
