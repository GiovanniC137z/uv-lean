import UV.BackgroundFunctionalWard
import UV.ContinuumLegendreAdmission

/-! The background identity on the actual continuum source functional.
Finite species contractions are inside the spacetime weak integral.  Their
representation coefficients can belong to the full coefficient algebra;
no rational-charge or diagonal-representation restriction is imposed. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace UV

variable {I : Type*} [Fintype I]
  {A : Type*} [Ring A] [Algebra ℚ A] {σA : GradingInvolution A}

theorem background_ordered_dual_pairing
    (D : GradedDerivative σA false) (T : I → I → A) (J φ : I → A)
    (hJ : ∀ i, D.d (J i) = -(∑ j, J j * T j i))
    (hφ : ∀ i, D.d (φ i) = ∑ j, T i j * φ j) :
    D.d (sourcePairing J φ) = 0 := by
  simp only [sourcePairing, map_sum, D.leibniz, Bool.false_eq_true, ite_false,
    hJ, hφ, neg_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, mul_assoc]
  rw [Finset.sum_comm (f := fun i j => J j * (T j i * φ i))]
  exact neg_add_cancel _

section Continuum

variable {X : Type*} [MeasurableSpace X]
  [Algebra ℝ A] [TopologicalSpace A] [SeparatingDual ℝ A]

def continuumSpeciesSourcePairing (μ : Measure X) (J φ : X → I → A) : A :=
  weakIntegral μ (fun x => sourcePairing (J x) (φ x))

theorem background_continuum_species_pairing
    (μ : Measure X) (D : GradedDerivative σA false)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (T : X → I → I → A) (J φ : X → I → A)
    (hJ : ∀ x i, D.d (J x i) = -(∑ j, J x j * T x j i))
    (hφ : ∀ x i, D.d (φ x i) = ∑ j, T x i j * φ x j)
    (hI : WeakIntegrable μ (fun x => sourcePairing (J x) (φ x))) :
    D.d (continuumSpeciesSourcePairing μ J φ) = 0 := by
  rw [continuumSpeciesSourcePairing, weakIntegral_gradedDerivative μ D LD hLD hI]
  have he : (fun x => D.d (sourcePairing (J x) (φ x))) = fun _ => (0 : A) := by
    funext x
    exact background_ordered_dual_pairing D (T x) (J x) (φ x) (hJ x) (hφ x)
  rw [he, weakIntegral_zero]

theorem background_continuum_exponent_invariant
    (μ : Measure X) (D : GradedDerivative σA false)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (T : X → I → I → A) (J φ : X → I → A) (S : A)
    (hS : D.d S = 0)
    (hJ : ∀ x i, D.d (J x i) = -(∑ j, J x j * T x j i))
    (hφ : ∀ x i, D.d (φ x i) = ∑ j, T x i j * φ x j)
    (hI : WeakIntegrable μ (fun x => sourcePairing (J x) (φ x))) :
    D.d (-S + continuumSpeciesSourcePairing μ J φ) = 0 := by
  rw [map_add, map_neg, hS,
    background_continuum_species_pairing μ D LD hLD T J φ hJ hφ hI, neg_zero, add_zero]

end Continuum

section Pipeline

variable {X : Type*} [MeasurableSpace X]
  [Algebra ℝ A] [TopologicalSpace A] [SeparatingDual ℝ A] [T2Space A]
  {B C : Type*} [Ring B] [Algebra ℚ B] [Algebra ℂ B] [TopologicalSpace B] [T2Space B]
  [Ring C] [Algebra ℚ C] [Algebra ℝ C] [TopologicalSpace C] [SeparatingDual ℝ C]
  {σB : GradingInvolution B} {σC : GradingInvolution C}

/-- The source assumes covariance of the action, expectation, common domain
and mean-field map.  Under those inputs this theorem derives the actual
continuum effective-action Ward identity from its exponential integral. -/
theorem background_continuum_functional_ward
    (μ : Measure X) (D : GradedDerivative σA false)
    (Db : GradedDerivative σB false) (Dc : GradedDerivative σC false)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (LC : C →L[ℝ] C) (hLC : ∀ f, LC f = Dc.d f)
    (T : X → I → I → A) (J φ : X → I → A) (S : A)
    (hS : D.d S = 0)
    (hJ : ∀ x i, D.d (J x i) = -(∑ j, J x j * T x j i))
    (hφ : ∀ x i, D.d (φ x i) = ∑ j, T x i j * φ x j)
    (hI : WeakIntegrable μ (fun x => sourcePairing (J x) (φ x)))
    (E : A →ₗ[ℚ] B) (hmeasure : ∀ f, Db.d (E f) = E (D.d f))
    (hD : Continuous D.d) (hDb : Continuous Db.d)
    (hscalar : ∀ z : ℂ, Db.d (algebraMap ℂ B z) = 0)
    (hexp : Summable (formalExpCoefficient (-S + continuumSpeciesSourcePairing μ J φ)))
    (center : ℂ)
    (hlog : Summable (localBodyLogTerm center
      (completedBRSTPartition E (-S + continuumSpeciesSourcePairing μ J φ))))
    (pull : B →ₐ[ℚ] C) (hmap : ∀ f, Dc.d (pull f) = pull (Db.d f))
    (meanT : X → I → I → C) (meanJ meanφ : X → I → C)
    (hmeanJ : ∀ x i, Dc.d (meanJ x i) = -(∑ j, meanJ x j * meanT x j i))
    (hmeanφ : ∀ x i, Dc.d (meanφ x i) = ∑ j, meanT x i j * meanφ x j)
    (hmeanI : WeakIntegrable μ (fun x => sourcePairing (meanJ x) (meanφ x))) :
    Dc.d (continuumSpeciesSourcePairing μ meanJ meanφ -
      pull (localBodyLog center
        (completedBRSTPartition E (-S + continuumSpeciesSourcePairing μ J φ)))) = 0 := by
  have hX := background_continuum_exponent_invariant μ D LD hLD T J φ S hS hJ hφ hI
  have hZ : Db.d (completedBRSTPartition E (-S + continuumSpeciesSourcePairing μ J φ)) = 0 := by
    rw [completedBRSTPartition, hmeasure,
      completed_background_exponential_invariant D hD hX hexp, map_zero]
  have hW := local_body_log_ward Db hDb hscalar hZ hlog
  rw [map_sub, background_continuum_species_pairing μ Dc LC hLC meanT meanJ meanφ
    hmeanJ hmeanφ hmeanI, hmap, hW, map_zero, sub_self]

end Pipeline

end UV
