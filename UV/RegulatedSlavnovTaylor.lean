import UV.GradedLogarithmVariation
import UV.ContinuumLegendreST

/-! The nonzero regulator insertion from the actual partition exponential
through its local logarithm and the ordinary Legendre transform.  No
regulator is subtracted from the Legendre action. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace UV

section Partition

variable {A B : Type*} [Ring A] [Algebra ℚ A]
  [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
  [Ring B] [Algebra ℚ B] [Algebra ℂ B]
  [TopologicalSpace B] [T2Space B] [IsTopologicalRing B]
  {σA : GradingInvolution A} {σB : GradingInvolution B}

def regulatedBRSTInsertion (E : A →ₗ[ℚ] B) (s : GradedDerivative σA true)
    (X R : A) : B :=
  Ring.inverse (completedBRSTPartition E X) * E (s.d R * completedBRSTExp X)

omit [TopologicalSpace A] [T2Space A] [IsTopologicalRing A] in
theorem regulated_exponent_source_identity
    (s Q : GradedDerivative σA true) (X R : A)
    (hX : Q.d X = -s.d X) (hR : Q.d R = 0) :
    Q.d (X - R) = -s.d (X - R) - s.d R := by
  rw [map_sub, map_sub, hX, hR, sub_zero]
  abel

theorem regulated_connected_ST_insertion
    (hA : SupercommutativeGrading σA) (hB : SupercommutativeGrading σB)
    (s Q : GradedDerivative σA true) (Db : GradedDerivative σB true)
    (E : A →ₗ[ℚ] B) (X R : A)
    (hX : σA.parity X = X)
    (hsource : Q.d X = -s.d X - s.d R)
    (hinvariant : ∀ f, E (s.d f) = 0)
    (hdiff : ∀ f, Db.d (E f) = E (Q.d f))
    (hEparity : ∀ f, σB.parity (E f) = E (σA.parity f))
    (hQ : Continuous Q.d) (hs : Continuous s.d) (hDb : Continuous Db.d)
    (hσA : Continuous σA.parity)
    (hscalar : ∀ z : ℂ, Db.d (algebraMap ℂ B z) = 0)
    (hparity : ∀ z : ℂ, σB.parity (algebraMap ℂ B z) = algebraMap ℂ B z)
    (hexp : Summable (formalExpCoefficient X))
    (hunit : IsUnit (completedBRSTPartition E X)) (c : ℂ)
    (hlog : Summable (localBodyLogTerm c (completedBRSTPartition E X)))
    (hgeom : Summable (fun n : ℕ =>
      (-(algebraMap ℂ B c⁻¹ * completedBRSTPartition E X - 1)) ^ n)) :
    Db.d (localBodyLog c (completedBRSTPartition E X)) = -regulatedBRSTInsertion E s X R := by
  have hZ := completed_partition_even E hX hσA hexp hEparity
  rw [local_body_log_derivative hB Db hDb hscalar hparity hZ hunit c hlog hgeom,
    regulated_partition_insertion hA s Q Db E X R hX hsource hinvariant hdiff hQ hs hexp,
    mul_neg]
  rfl

omit [T2Space A] [IsTopologicalRing A] [Algebra ℂ B]
  [TopologicalSpace B] [T2Space B] [IsTopologicalRing B] in
theorem regulatedBRSTInsertion_zero_of_inert
    (E : A →ₗ[ℚ] B) (s : GradedDerivative σA true) (X R : A)
    (hR : s.d R = 0) : regulatedBRSTInsertion E s X R = 0 := by
  rw [regulatedBRSTInsertion, hR, zero_mul, map_zero, mul_zero]

omit [T2Space A] [IsTopologicalRing A] [Algebra ℂ B]
  [TopologicalSpace B] [T2Space B] [IsTopologicalRing B] in
theorem regulatedBRSTInsertion_zero_of_exact
    (E : A →ₗ[ℚ] B) (s : ClosedBRST σA) (X Υ : A) :
    regulatedBRSTInsertion E s.derivative X (s.derivative.d Υ) = 0 :=
  regulatedBRSTInsertion_zero_of_inert E s.derivative X _ (s.nilpotent Υ)

end Partition

section FiniteLegendre

variable {I A B : Type*} [Fintype I] [DecidableEq I]
  [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
  [TopologicalSpace A] [TopologicalSpace B] [T2Space B] [IsTopologicalRing B]
  {σA : GradingInvolution A} {σB : GradingInvolution B} {ε : I → Bool} {W : A}

theorem graded_legendre_master_value
    (c : GradedLegendreChart I A B σA σB ε W) (hB : SupercommutativeGrading σB)
    (hW : σA.parity W = W) :
    (1 / 2 : ℚ) • canonicalAntibracket c.target (gradedLegendreAction c) (gradedLegendreAction c) =
      -c.pull (∑ i, c.source.coord (Sum.inl i) * (c.source.coordD (Sum.inr i)).d W) := by
  rw [canonical_antibracket_even c.target hB (graded_legendre_even c hW), smul_smul]
  norm_num
  simp_rw [graded_legendre_right_field_derivative c hB hW,
    graded_legendre_left_antifield_derivative c hB]
  simp only [mul_neg, Finset.sum_neg_distrib]

end FiniteLegendre

section WeakLegendre

variable {X A B : Type*} [MeasurableSpace X]
  [Ring A] [Algebra ℚ A] [Algebra ℝ A] [TopologicalSpace A]
  [IsTopologicalRing A] [ContinuousSMul ℝ A] [T2Space A] [SeparatingDual ℝ A]
  [Ring B] [Algebra ℚ B] [Algebra ℝ B] [TopologicalSpace B]
  [IsTopologicalRing B] [ContinuousSMul ℝ B] [T2Space B] [SeparatingDual ℝ B]
  {μ : Measure X} {σA : GradingInvolution A} {σB : GradingInvolution B}
  {ε : X → Bool} {W : A} {G : Type*} {T : Bool → Type*}

omit [IsTopologicalRing A] [T2Space A] [SeparatingDual ℝ A] in
/-- The complete nonzero Legendre transfer.  Its sign is determined by the
ordinary, unsubtracted source-first Legendre transform. -/
theorem weak_continuum_legendre_master_value
    (c : WeakContinuumLegendreDomain μ σA σB ε W G T)
    (hW : σA.parity W = W) :
    (1 / 2 : ℚ) • weakCanonicalAntibracket c
      (weakEffectiveActionGradients c hW) (weakEffectiveActionGradients c hW) =
      -c.pull (c.sourceWard.d W) := by
  let ψ : X → B := fun x => c.pull ((c.sourceAfD x).d W)
  have hp (x : X) : σB.parity (ψ x) = koszulSign (!(ε x)) • ψ x := by
    dsimp only [ψ]
    rw [← c.preserves_parity]
    have h := gradedDerivative_homogeneous_value (p := false) (c.sourceAfD x)
      (by simpa [koszulSign] using hW)
    simpa [map_smul] using congrArg c.pull h
  have hl (x : X) : σB.parity (-ψ x) = koszulSign (!(ε x)) • (-ψ x) := by
    rw [map_neg, hp, smul_neg]
  have he (x : X) := weak_even_gradient_integrand c.supercommutative (ε x)
    (c.source x) (-ψ x) (c.source_parity x) (hl x)
  have hi : WeakIntegrable μ (fun x => c.source x * (-ψ x)) := by
    simpa only [ψ, mul_neg] using (c.ward_integrable W).neg
  have hbr : weakCanonicalAntibracket c
      (weakEffectiveActionGradients c hW) (weakEffectiveActionGradients c hW) =
      (2 : ℚ) • weakIntegral μ (fun x => c.source x * (-ψ x)) := by
    unfold weakCanonicalAntibracket
    change weakIntegral μ (fun x => c.source x * (-ψ x) -
      (if !(ε x) then σB.parity (-ψ x) else -ψ x) *
        (if ε x then σB.parity (c.source x) else c.source x)) = _
    rw [show (fun x => c.source x * (-ψ x) -
      (if !(ε x) then σB.parity (-ψ x) else -ψ x) *
        (if ε x then σB.parity (c.source x) else c.source x)) =
        fun x => c.source x * (-ψ x) + c.source x * (-ψ x) from funext he,
      weakIntegral_add hi hi, two_smul ℚ]
  rw [hbr, smul_smul]
  norm_num
  rw [weakIntegral_neg (c.ward_integrable W), ← c.ward_representation W]

omit [IsTopologicalRing A] [T2Space A] [SeparatingDual ℝ A] in
theorem weak_regulated_ST_from_connected_insertion
    (c : WeakContinuumLegendreDomain μ σA σB ε W G T)
    (hW : σA.parity W = W) (insertion : A)
    (hWard : c.sourceWard.d W = -insertion) :
    (1 / 2 : ℚ) • weakCanonicalAntibracket c
      (weakEffectiveActionGradients c hW) (weakEffectiveActionGradients c hW) =
      c.pull insertion := by
  rw [weak_continuum_legendre_master_value c hW, hWard, map_neg, neg_neg]

omit [SeparatingDual ℝ A] in
/-- Both regulated identities in one theorem, starting from the actual
expectation of the exponential and the actual local logarithm.  The only
functional-input hypotheses concern invariant integration, differentiation,
the source action on the exponent, and the common convergent domain. -/
theorem continuum_regulated_ST_from_partition
    [Algebra ℂ A] {Raw : Type*} [Ring Raw] [Algebra ℚ Raw]
    [TopologicalSpace Raw] [T2Space Raw] [IsTopologicalRing Raw]
    {σRaw : GradingInvolution Raw}
    (hRaw : SupercommutativeGrading σRaw) (hA : SupercommutativeGrading σA)
    (s Q : GradedDerivative σRaw true) (E : Raw →ₗ[ℚ] A)
    (exponent regulator : Raw) (center : ℂ)
    (c : WeakContinuumLegendreDomain μ σA σB ε W G T)
    (hWdef : W = localBodyLog center (completedBRSTPartition E exponent))
    (hW : σA.parity W = W) (hX : σRaw.parity exponent = exponent)
    (hsource : Q.d exponent = -s.d exponent - s.d regulator)
    (hinvariant : ∀ f, E (s.d f) = 0)
    (hdiff : ∀ f, c.sourceWard.d (E f) = E (Q.d f))
    (hEparity : ∀ f, σA.parity (E f) = E (σRaw.parity f))
    (hQ : Continuous Q.d) (hs : Continuous s.d) (hDb : Continuous c.sourceWard.d)
    (hσRaw : Continuous σRaw.parity)
    (hscalar : ∀ z : ℂ, c.sourceWard.d (algebraMap ℂ A z) = 0)
    (hparity : ∀ z : ℂ, σA.parity (algebraMap ℂ A z) = algebraMap ℂ A z)
    (hexp : Summable (formalExpCoefficient exponent))
    (hunit : IsUnit (completedBRSTPartition E exponent))
    (hlog : Summable (localBodyLogTerm center (completedBRSTPartition E exponent)))
    (hgeom : Summable (fun n : ℕ =>
      (-(algebraMap ℂ A center⁻¹ * completedBRSTPartition E exponent - 1)) ^ n)) :
    c.sourceWard.d W = -regulatedBRSTInsertion E s exponent regulator ∧
      (1 / 2 : ℚ) • weakCanonicalAntibracket c
        (weakEffectiveActionGradients c hW) (weakEffectiveActionGradients c hW) =
        c.pull (regulatedBRSTInsertion E s exponent regulator) := by
  have hw : c.sourceWard.d W = -regulatedBRSTInsertion E s exponent regulator := by
    calc
      c.sourceWard.d W = c.sourceWard.d (localBodyLog center (completedBRSTPartition E exponent)) :=
        congrArg c.sourceWard.d hWdef
      _ = _ := regulated_connected_ST_insertion hRaw hA s Q c.sourceWard E exponent regulator
        hX hsource hinvariant hdiff hEparity hQ hs hDb hσRaw hscalar hparity hexp hunit
        center hlog hgeom
  exact ⟨hw, weak_regulated_ST_from_connected_insertion c hW _ hw⟩

end WeakLegendre

end UV
