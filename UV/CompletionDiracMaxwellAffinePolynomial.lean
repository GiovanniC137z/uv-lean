import UV.CompletionDiracMaxwellPhotonMarks
import Lean.Util.CollectAxioms

/-! Coefficient extraction from the actual finite Gaussian affine source.

The random polynomial is the explicit determinant expansion over a
permutation and its chosen interaction positions. Multiplication by the
external photon word precedes every Gaussian integral. Every coefficient
is integrable by the joint positional Wick identity, and finite linearity
then identifies the expected coefficient with the coefficient of the
expected polynomial. No coefficient/expectation interchange is assumed.
-/

noncomputable section
open MeasureTheory Matrix Polynomial

namespace UV.ExpandedFredholm

def maxwellAffineChoiceWeight {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℂ) (σ : Equiv.Perm α) (t : Finset α) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ tᶜ, B (σ i) i

def maxwellAffineRandomPolynomial {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum)
    (c : α → α → Fin 4 → ℂ) (ω : MaxwellGaussianSample) : ℂ[X] :=
  ∑ σ : Equiv.Perm α, ∑ t : Finset α, Polynomial.monomial t.card
    (maxwellAffineChoiceWeight B σ t *
      ∏ i : t, maxwellFiniteVertex (fun j : t => p (σ j) j)
        (fun j : t => c (σ j) j) ω i)

def maxwellAffineExpectedPolynomial {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum)
    (c : α → α → Fin 4 → ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) : ℂ[X] :=
  ∑ σ : Equiv.Perm α, ∑ t : Finset α, Polynomial.monomial t.card
    (maxwellAffineChoiceWeight B σ t *
      maxwellMarkedVertexWick (fun i : t => p (σ i) i)
        (fun i : t => c (σ i) i) ep em)

theorem maxwell_finite_vertex_scale {α : Type*}
    (p : α → MaxwellMomentum) (c : α → Fin 4 → ℂ)
    (z : ℂ) (ω : MaxwellGaussianSample) (i : α) :
    maxwellFiniteVertex p (fun j μ => z * c j μ) ω i =
      z * maxwellFiniteVertex p c ω i := by
  simp only [maxwellFiniteVertex, Finset.mul_sum, mul_assoc]

theorem maxwell_affine_matrix_parameter {α : Type*}
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum)
    (c : α → α → Fin 4 → ℂ) (ω : MaxwellGaussianSample) (z : ℂ) :
    maxwellFiniteAffineMatrix B p (fun i j μ => z * c i j μ) ω =
      B + z • (maxwellFiniteAffineMatrix B p c ω - B) := by
  ext i j
  simp only [maxwellFiniteAffineMatrix, maxwell_finite_vertex_scale,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The pointwise determinant expansion precedes all averaging. -/
theorem maxwell_affine_determinant_expansion {α : Type*}
    [Fintype α] [DecidableEq α] (B : Matrix α α ℂ)
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ω : MaxwellGaussianSample) :
    (maxwellFiniteAffineMatrix B p c ω).det =
      ∑ σ : Equiv.Perm α, ∑ t : Finset α, maxwellAffineChoiceWeight B σ t *
        ∏ i : t, maxwellFiniteVertex (fun j : t => p (σ j) j)
          (fun j : t => c (σ j) j) ω i := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [maxwellFiniteAffineMatrix]
  conv_lhs => arg 2; arg 2; ext i; rw [add_comm]
  rw [Fintype.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [maxwellAffineChoiceWeight, maxwellFiniteVertex]
  rw [← Finset.prod_attach t]
  ac_rfl

theorem maxwell_affine_random_polynomial_eval {α : Type*}
    [Fintype α] [DecidableEq α] (B : Matrix α α ℂ)
    (p : α → α → MaxwellMomentum) (c : α → α → Fin 4 → ℂ)
    (ω : MaxwellGaussianSample) (z : ℂ) :
    (maxwellAffineRandomPolynomial B p c ω).eval z =
      (maxwellFiniteAffineMatrix B p (fun i j μ => z * c i j μ) ω).det := by
  classical
  rw [maxwell_affine_determinant_expansion]
  simp only [maxwellAffineRandomPolynomial, Polynomial.eval_finset_sum,
    Polynomial.eval_monomial, maxwell_finite_vertex_scale,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Each coefficient of the original random polynomial, multiplied by
the same external observable, has the claimed joint Wick integral. -/
theorem maxwell_affine_coefficient_integral {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum)
    (c : α → α → Fin 4 → ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) (n : ℕ) :
    Integrable (fun ω => (maxwellAffineRandomPolynomial B p c ω).coeff n *
      maxwellPhotonWord ep em ω) maxwellGaussianMeasure ∧
    (∫ ω, (maxwellAffineRandomPolynomial B p c ω).coeff n * maxwellPhotonWord ep em ω
      ∂maxwellGaussianMeasure) = (maxwellAffineExpectedPolynomial B p c ep em).coeff n := by
  classical
  let V := fun (σ : Equiv.Perm α) (t : Finset α) (ω : MaxwellGaussianSample) =>
    ∏ i : t, maxwellFiniteVertex (fun j : t => p (σ j) j)
      (fun j : t => c (σ j) j) ω i
  let F := fun (σ : Equiv.Perm α) (t : Finset α) (ω : MaxwellGaussianSample) =>
    if t.card = n then
      (maxwellAffineChoiceWeight B σ t * V σ t ω) * maxwellPhotonWord ep em ω else 0
  have hw (σ : Equiv.Perm α) (t : Finset α) :=
    maxwell_marked_vertex_product_wick (fun i : t => p (σ i) i)
      (fun i : t => c (σ i) i) ep em
  have hF (σ : Equiv.Perm α) (t : Finset α) : Integrable (F σ t) maxwellGaussianMeasure := by
    by_cases h : t.card = n
    · simpa only [F, if_pos h, V, mul_assoc] using
        (hw σ t).1.const_mul (maxwellAffineChoiceWeight B σ t)
    · simpa only [F, if_neg h] using
        (integrable_zero _ _ _ : Integrable (fun _ : MaxwellGaussianSample => (0 : ℂ)) maxwellGaussianMeasure)
  have hFe (σ : Equiv.Perm α) (t : Finset α) :
      (∫ ω, F σ t ω ∂maxwellGaussianMeasure) =
        if t.card = n then maxwellAffineChoiceWeight B σ t *
          maxwellMarkedVertexWick (fun i : t => p (σ i) i)
            (fun i : t => c (σ i) i) ep em else 0 := by
    by_cases h : t.card = n
    · simp only [F, if_pos h, mul_assoc]
      rw [integral_const_mul]
      exact congrArg (maxwellAffineChoiceWeight B σ t * ·) (hw σ t).2
    · simp only [F, if_neg h, integral_zero]
  have he : (fun ω => (maxwellAffineRandomPolynomial B p c ω).coeff n *
      maxwellPhotonWord ep em ω) = fun ω => ∑ σ : Equiv.Perm α, ∑ t : Finset α, F σ t ω := by
    funext ω
    simp only [maxwellAffineRandomPolynomial, Polynomial.finset_sum_coeff,
      Polynomial.coeff_monomial, Finset.sum_mul, ite_mul, zero_mul, F, V]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun t _ => hF σ t)), ?_⟩
  rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun t _ => hF σ t))]
  simp only [maxwellAffineExpectedPolynomial, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum _ (fun t _ => hF σ t)]
  exact Finset.sum_congr rfl fun t _ => hFe σ t

/-- The finite expected polynomial is the expectation of the full
random polynomial at every complex argument, with the observable kept
inside the same integral. -/
theorem maxwell_affine_polynomial_integral_eval {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum)
    (c : α → α → Fin 4 → ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) (z : ℂ) :
    Integrable (fun ω => (maxwellAffineRandomPolynomial B p c ω).eval z *
      maxwellPhotonWord ep em ω) maxwellGaussianMeasure ∧
    (∫ ω, (maxwellAffineRandomPolynomial B p c ω).eval z * maxwellPhotonWord ep em ω
      ∂maxwellGaussianMeasure) = (maxwellAffineExpectedPolynomial B p c ep em).eval z := by
  classical
  let F := fun (σ : Equiv.Perm α) (t : Finset α) (ω : MaxwellGaussianSample) =>
    (maxwellAffineChoiceWeight B σ t *
      ((∏ i : t, maxwellFiniteVertex (fun j : t => p (σ j) j)
        (fun j : t => c (σ j) j) ω i) * maxwellPhotonWord ep em ω)) * z ^ t.card
  have hw (σ : Equiv.Perm α) (t : Finset α) :=
    maxwell_marked_vertex_product_wick (fun i : t => p (σ i) i)
      (fun i : t => c (σ i) i) ep em
  have hF (σ : Equiv.Perm α) (t : Finset α) : Integrable (F σ t) maxwellGaussianMeasure :=
    ((hw σ t).1.const_mul (maxwellAffineChoiceWeight B σ t)).mul_const _
  have he : (fun ω => (maxwellAffineRandomPolynomial B p c ω).eval z *
      maxwellPhotonWord ep em ω) = fun ω => ∑ σ : Equiv.Perm α, ∑ t : Finset α, F σ t ω := by
    funext ω
    simp only [maxwellAffineRandomPolynomial, Polynomial.eval_finset_sum,
      Polynomial.eval_monomial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [F]
    ring
  rw [he]
  refine ⟨integrable_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun t _ => hF σ t)), ?_⟩
  rw [integral_finset_sum _ (fun σ _ => integrable_finset_sum _ (fun t _ => hF σ t))]
  simp only [maxwellAffineExpectedPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum _ (fun t _ => hF σ t)]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [F]
  rw [integral_mul_const, integral_const_mul, (hw σ t).2]

theorem maxwell_affine_expected_polynomial_eval {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℂ) (p : α → α → MaxwellMomentum)
    (c : α → α → Fin 4 → ℂ) (ep : β → MaxwellMomentum) (em : β → Fin 4) (z : ℂ) :
    (maxwellAffineExpectedPolynomial B p c ep em).eval z =
      maxwellMarkedFiniteDetWick B p (fun i j μ => z * c i j μ) ep em := by
  rw [← (maxwell_affine_polynomial_integral_eval B p c ep em z).2]
  simp_rw [maxwell_affine_random_polynomial_eval]
  exact (maxwell_marked_affine_determinant_wick B p (fun i j μ => z * c i j μ) ep em).2

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Gaussian affine coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_finite_vertex_scale,
    `UV.ExpandedFredholm.maxwell_affine_matrix_parameter,
    `UV.ExpandedFredholm.maxwell_affine_determinant_expansion,
    `UV.ExpandedFredholm.maxwell_affine_random_polynomial_eval,
    `UV.ExpandedFredholm.maxwell_affine_coefficient_integral,
    `UV.ExpandedFredholm.maxwell_affine_polynomial_integral_eval,
    `UV.ExpandedFredholm.maxwell_affine_expected_polynomial_eval]
  for name in roots do
    unless env.contains name do throwError "Missing Gaussian affine coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Gaussian affine coefficient axiom {dependency}"
  Lean.logInfo m!"Gaussian affine coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Gaussian affine coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Gaussian affine coefficient transitive axioms: {state.axioms.toList}"
