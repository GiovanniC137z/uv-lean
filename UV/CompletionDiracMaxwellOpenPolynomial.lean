import UV.CompletionDiracMaxwellAffinePolynomial
import UV.CompletionDiracMaxwellOpenPhotonSource
import UV.CompletionDiracMaxwellClosedCoefficients
import Lean.Util.CollectAxioms

/-! Exact coefficient expectation for the physical bordered source.

One almost-everywhere matrix equality at unit charge determines the
entire affine matrix pencil. This gives an almost-everywhere equality
of the full random polynomials, without intersecting uncountably many
parameter-dependent null sets. The generic finite coefficient theorem
then identifies the actual Gaussian expectation and its derivatives.
The terminal free inverse and every external photon remain in place.
-/

noncomputable section
open MeasureTheory Matrix Polynomial

namespace UV.ExpandedFredholm

variable {r β : Type*} [Fintype r] [DecidableEq r] [Fintype β]

def maxwellParentOpenPhotonPolynomial (m L : ℝ) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) : ℂ[X] :=
  maxwellAffineExpectedPolynomial (maxwellParentOpenBase m s R Q)
    (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s 1) p η

omit [Fintype r] [DecidableEq r] [Fintype β] in
theorem maxwell_parent_open_coefficient_scale (m L : ℝ) (s : Finset MaxwellMomentum) (z : ℂ) :
    (fun i j : MaxwellParentIndex s ⊕ r => fun μ =>
      z * maxwellParentOpenCoefficient m L s 1 i j μ) =
      maxwellParentOpenCoefficient m L s z := by
  funext i j μ
  rcases i with i | a <;> rcases j with j | b
  · simp only [maxwellParentOpenCoefficient, mul_one]
    ring
  · simp only [maxwellParentOpenCoefficient, mul_zero]
  · simp only [maxwellParentOpenCoefficient, mul_zero]
  · simp only [maxwellParentOpenCoefficient, mul_zero]

omit [Fintype r] [DecidableEq r] [Fintype β] in
theorem maxwell_parent_open_matrix_parameter {m : ℝ} (hm : 0 < m) (L : ℝ)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    maxwellParentOpenMatrix hm L x s z R Q =
      maxwellParentOpenBase m s R Q +
        z • (maxwellParentOpenMatrix hm L x s 1 R Q - maxwellParentOpenBase m s R Q) := by
  ext i j
  rcases i with i | a <;> rcases j with j | b <;>
    simp only [maxwellParentOpenMatrix, maxwellParentOpenBase,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

omit [Fintype β] in
/-- A single AE matrix identity determines all charge coefficients of
the same literal parent source polynomial. -/
theorem maxwell_parent_open_random_polynomial_ae_eq {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) :
    ∀ᵐ ω ∂maxwellGaussianMeasure,
      maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s R Q =
        maxwellAffineRandomPolynomial (maxwellParentOpenBase m s R Q)
          (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s 1) ω := by
  filter_upwards [maxwell_parent_open_matrix_affine hm hL s 1 R Q] with ω hω
  have he (z : ℂ) :
      maxwellParentOpenMatrix hm L (maxwellGaussianSeed L ω) s z R Q =
        maxwellFiniteAffineMatrix (maxwellParentOpenBase m s R Q)
          (maxwellParentOpenTransfer s)
          (fun i j μ => z * maxwellParentOpenCoefficient m L s 1 i j μ) ω := by
    rw [maxwell_parent_open_matrix_parameter, maxwell_affine_matrix_parameter, hω]
  apply Polynomial.funext
  intro z
  rw [maxwell_parent_open_polynomial_eval, maxwell_affine_random_polynomial_eval]
  exact congrArg Matrix.det (he z)

theorem maxwell_parent_open_photon_polynomial_eval [DecidableEq β]
    (m L : ℝ) (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    (maxwellParentOpenPhotonPolynomial m L s R Q p η).eval z =
      maxwellParentOpenPhotonGraphSum m L s z R Q p η := by
  rw [maxwellParentOpenPhotonPolynomial, maxwell_affine_expected_polynomial_eval,
    maxwell_parent_open_coefficient_scale]
  rfl

/-- The actual finite expected source is this polynomial at every
charge, including zeros of the interacting charged determinant. -/
theorem maxwell_parent_open_photon_expectation_polynomial {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) :
    (fun z => ∫ ω, maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω)
      s z R Q * maxwellPhotonWord p η ω ∂maxwellGaussianMeasure) =
      (maxwellParentOpenPhotonPolynomial m L s R Q p η).eval := by
  classical
  funext z
  exact (maxwell_parent_open_photon_graph_identity hm hL s z R Q p η).2.trans
    (maxwell_parent_open_photon_polynomial_eval m L s z R Q p η).symm

/-- Coefficient extraction commutes with the actual finite Gaussian
expectation because its literal coefficient is proved integrable. -/
theorem maxwell_parent_open_photon_coefficient_integral {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (n : ℕ) :
    Integrable (fun ω =>
      (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s R Q).coeff n *
        maxwellPhotonWord p η ω) maxwellGaussianMeasure ∧
    (∫ ω, (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s R Q).coeff n *
      maxwellPhotonWord p η ω ∂maxwellGaussianMeasure) =
      (maxwellParentOpenPhotonPolynomial m L s R Q p η).coeff n := by
  have h := maxwell_affine_coefficient_integral (maxwellParentOpenBase m s R Q)
    (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s 1) p η n
  have he : (fun ω =>
      (maxwellParentOpenPolynomial hm L (maxwellGaussianSeed L ω) s R Q).coeff n *
        maxwellPhotonWord p η ω) =ᵐ[maxwellGaussianMeasure]
      (fun ω => (maxwellAffineRandomPolynomial (maxwellParentOpenBase m s R Q)
        (maxwellParentOpenTransfer s) (maxwellParentOpenCoefficient m L s 1) ω).coeff n *
        maxwellPhotonWord p η ω) := by
    filter_upwards [maxwell_parent_open_random_polynomial_ae_eq hm hL s R Q] with ω hω
    rw [hω]
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

theorem maxwell_parent_open_photon_taylor_coefficient {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (s : Finset MaxwellMomentum)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (p : β → MaxwellMomentum) (η : β → Fin 4) (n : ℕ) :
    iteratedDeriv n (fun z => ∫ ω,
      maxwellParentBorderedCutoff hm L (maxwellGaussianSeed L ω) s z R Q *
        maxwellPhotonWord p η ω ∂maxwellGaussianMeasure) 0 / (n.factorial : ℂ) =
      (maxwellParentOpenPhotonPolynomial m L s R Q p η).coeff n := by
  rw [maxwell_parent_open_photon_expectation_polynomial hm hL s R Q p η]
  exact complex_polynomial_taylor_coefficient _ n

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Physical open coefficient audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_parent_open_coefficient_scale,
    `UV.ExpandedFredholm.maxwell_parent_open_matrix_parameter,
    `UV.ExpandedFredholm.maxwell_parent_open_random_polynomial_ae_eq,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_polynomial_eval,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_expectation_polynomial,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_coefficient_integral,
    `UV.ExpandedFredholm.maxwell_parent_open_photon_taylor_coefficient]
  for name in roots do
    unless env.contains name do throwError "Missing physical open coefficient root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved physical open coefficient axiom {dependency}"
  Lean.logInfo m!"Physical open coefficient roots passed: {roots.size}"
  Lean.logInfo m!"Physical open coefficient namespace audit passed: {names.length}"
  Lean.logInfo m!"Physical open coefficient transitive axioms: {state.axioms.toList}"
