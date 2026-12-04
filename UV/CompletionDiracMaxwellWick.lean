import UV.CompletionDiracMaxwellLaw
import UV.FiniteGaussianWick
import Lean.Util.CollectAxioms

/-! All-product Wick identification for the constructed ordinary Maxwell field.

Every finite word is transported through the exact finite-coordinate
projection of the actual infinite product law. Repeated coordinate labels
are collected before applying the finite Gaussian theorem. No independence
of repeated observations, Wick rule, or source identity is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Polynomial
open UV.MarkedRoot.OrderedAction
open scoped Topology ComplexConjugate NNReal

namespace UV.ExpandedFredholm

private theorem maxwell_source_gaussian_one : sourceGaussian 1 = gaussianReal 0 1 := by
  rw [sourceGaussian, UV.ContinueCurvatureGaussian.sourceGaussianBase_eq_gaussianReal,
    gaussianReal_map_const_mul]
  congr 1
  · simp
  · apply NNReal.eq
    norm_num [Real.sq_sqrt]

private def maxwellComplexPolynomial (c : ℂ) : ℝ[X] :=
  Polynomial.C c.re + Polynomial.C c.im * Polynomial.X

private theorem maxwell_complex_polynomial_eval (c : ℂ) :
    Polynomial.aeval Complex.I (maxwellComplexPolynomial c) = c := by
  simpa only [maxwellComplexPolynomial, map_add, map_mul, aeval_C, aeval_X,
    RCLike.algebraMap_eq_ofReal] using Complex.re_add_im c

set_option maxHeartbeats 1200000 in
/-- The exact finite-coordinate complex Wick theorem under the already
constructed countable Gaussian measure. -/
theorem maxwell_finite_coordinate_wick {α : Type*}
    (S : Finset MaxwellGaussianIndex) (w : α → S → ℂ) (l : List α) :
    let F := fun i (ω : MaxwellGaussianSample) => ∑ j : S, w i j * (ω j : ℂ)
    let K := fun i j => ∑ k : S, w i k * w j k
    Integrable (fun ω => (l.map fun i => F i ω).prod) maxwellGaussianMeasure ∧
      (∫ ω, (l.map fun i => F i ω).prod ∂maxwellGaussianMeasure) = pairingSum K l := by
  classical
  intro F K
  have h := complex_poly_wick (fun _ : S => (1 : ℝ)) (fun _ => zero_le_one)
    (fun i j => maxwellComplexPolynomial (w i j)) l
  simp only [maxwell_complex_polynomial_eval, Complex.ofReal_one, mul_one] at h
  have hν : MarkedPhoton.coordinateLaw (fun _ : S => (1 : ℝ)) =
      Measure.pi (fun _ : S => gaussianReal 0 1) := by
    simp only [MarkedPhoton.coordinateLaw, maxwell_source_gaussian_one]
  rw [hν] at h
  have hp : MeasurePreserving S.restrict maxwellGaussianMeasure
      (Measure.pi (fun _ : S => gaussianReal 0 1)) :=
    ⟨Finset.measurable_restrict S,
      Measure.infinitePi_map_restrict (fun _ : MaxwellGaussianIndex => gaussianReal 0 1)⟩
  refine ⟨hp.integrable_comp_of_integrable h.1, ?_⟩
  exact (integral_restrict_infinitePi
    (fun _ : MaxwellGaussianIndex => gaussianReal 0 1) h.1.aestronglyMeasurable).trans h.2

/-- Arbitrary finite linear observations, with any collisions among
their raw coordinate labels, obey Wick's formula with their actual
bilinear two-point integrals. -/
theorem maxwell_indexed_complex_linear_wick {α K : Type*} [Fintype α] [Fintype K]
    (slot : α → K → MaxwellGaussianIndex) (a : α → K → ℂ) (l : List α) :
    let F := fun i (ω : MaxwellGaussianSample) => ∑ k : K, a i k * (ω (slot i k) : ℂ)
    Integrable (fun ω => (l.map fun i => F i ω).prod) maxwellGaussianMeasure ∧
      (∫ ω, (l.map fun i => F i ω).prod ∂maxwellGaussianMeasure) =
        pairingSum (fun i j => ∫ ω, F i ω * F j ω ∂maxwellGaussianMeasure) l := by
  classical
  intro F
  let S := Finset.univ.image (fun q : α × K => slot q.1 q.2)
  let w (i : α) (j : S) : ℂ := ∑ k, if slot i k = j.val then a i k else 0
  have he (i : α) (ω : MaxwellGaussianSample) :
      (∑ j : S, w i j * (ω j : ℂ)) = F i ω := by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    have hk : slot i k ∈ S :=
      Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩
    change (∑ j : S, (if slot i k = j.val then a i k else 0) * (ω j : ℂ)) = _
    let j₀ : S := ⟨slot i k, hk⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hh : slot i k ≠ j.val := fun e => hj (Subtype.ext e.symm)
      simp [hh]
    · simp
  have hw (xs : List α) :
      Integrable (fun ω => (xs.map fun i => F i ω).prod) maxwellGaussianMeasure ∧
        (∫ ω, (xs.map fun i => F i ω).prod ∂maxwellGaussianMeasure) =
          pairingSum (fun i j => ∑ k : S, w i k * w j k) xs := by
    simpa only [he] using maxwell_finite_coordinate_wick S w xs
  have hp (i j : α) :
      (∫ ω, F i ω * F j ω ∂maxwellGaussianMeasure) = ∑ k : S, w i k * w j k := by
    simpa [pairingSum, CurvatureWick.matchings] using (hw [i, j]).2
  refine ⟨(hw l).1, (hw l).2.trans ?_⟩
  simp only [hp]

/-- Every word in the actual Fourier coefficients has all positional
Maxwell pairings, including repeated momenta and repeated polarizations. -/
theorem maxwell_gaussian_coefficient_word_wick {α : Type*} [Fintype α]
    (p : α → MaxwellMomentum) (μ : α → Fin 4) (l : List α) :
    Integrable (fun ω => (l.map fun i => maxwellGaussianCoefficient (p i) (μ i) ω).prod)
      maxwellGaussianMeasure ∧
      (∫ ω, (l.map fun i => maxwellGaussianCoefficient (p i) (μ i) ω).prod
        ∂maxwellGaussianMeasure) =
      pairingSum (fun i j => if p i = -(p j) then
        ((maxwellTransverseEntry (p i) (μ i) (μ j) / ‖maxwellMomentum (p i)‖ ^ 2 : ℝ) : ℂ)
          else 0) l := by
  let slot (i : α) (k : Fin 4 × (Bool × Fin 2)) :=
    maxwellRealityGaussianSlot (p i) k.1 k.2
  let a (i : α) (k : Fin 4 × (Bool × Fin 2)) : ℂ :=
    ((maxwellTransverseEntry (p i) (μ i) k.1 / ‖maxwellMomentum (p i)‖ : ℝ) : ℂ) *
      maxwellRealityGaussianPhase k.2
  have he (i : α) (ω : MaxwellGaussianSample) :
      (∑ k : Fin 4 × (Bool × Fin 2), a i k * (ω (slot i k) : ℂ)) =
        maxwellGaussianCoefficient (p i) (μ i) ω := by
    simp only [a, slot, maxwellGaussianCoefficient, maxwellRealityGaussianCoefficient,
      Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  have h := maxwell_indexed_complex_linear_wick slot a l
  simpa only [he, maxwell_gaussian_coefficient_covariance] using h

/-- The same all-product Wick law for the recovered transverse Fourier
readouts of the actual Hilbert-valued Gaussian seed. -/
theorem maxwell_transverse_coordinate_word_wick {L : ℝ} (hL : 0 < L)
    {α : Type*} [Fintype α] (p : α → MaxwellMomentum) (μ : α → Fin 4) (l : List α) :
    Integrable (fun ω => (l.map fun i => maxwellTransverseCoefficientMap L (p i) (μ i)
      (maxwellGaussianSeed L ω)).prod) maxwellGaussianMeasure ∧
      (∫ ω, (l.map fun i => maxwellTransverseCoefficientMap L (p i) (μ i)
        (maxwellGaussianSeed L ω)).prod ∂maxwellGaussianMeasure) =
      pairingSum (fun i j => if p i = -(p j) then
        ((maxwellTransverseEntry (p i) (μ i) (μ j) / ‖maxwellMomentum (p i)‖ ^ 2 : ℝ) : ℂ)
          else 0) l := by
  have h := maxwell_gaussian_coefficient_word_wick p μ l
  have he : (fun ω => (l.map fun i => maxwellTransverseCoefficientMap L (p i) (μ i)
      (maxwellGaussianSeed L ω)).prod) =ᵐ[maxwellGaussianMeasure]
      (fun ω => (l.map fun i => maxwellGaussianCoefficient (p i) (μ i) ω).prod) := by
    filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
    simp only [hω]
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Actual Maxwell Wick audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_finite_coordinate_wick,
    `UV.ExpandedFredholm.maxwell_indexed_complex_linear_wick,
    `UV.ExpandedFredholm.maxwell_gaussian_coefficient_word_wick,
    `UV.ExpandedFredholm.maxwell_transverse_coordinate_word_wick]
  for name in roots do
    unless env.contains name do throwError "Missing actual Maxwell Wick root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved actual Maxwell Wick axiom {dependency}"
  Lean.logInfo m!"Actual Maxwell Wick roots passed: {roots.size}"
  Lean.logInfo m!"Actual Maxwell Wick namespace audit passed: {names.length}"
  Lean.logInfo m!"Actual Maxwell Wick transitive axioms: {state.axioms.toList}"
