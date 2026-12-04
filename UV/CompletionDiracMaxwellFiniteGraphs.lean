import UV.CompletionDiracMaxwellWick
import UV.CompletionDiracMaxwellCutoff
import UV.CompletionDeterminantOrderings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Util.CollectAxioms

/-! Exact finite determinant coefficients under the ordinary Maxwell law.

The determinant is expanded before expectation. Permutation signs, every
choice of an interaction row, every polarization and every positional
Gaussian pairing remain in the formula. In particular no same-vertex
contraction or closed determinant is discarded. The final specialization
uses the literal Fourier-spin compression of the constructed operator.
-/

noncomputable section
open MeasureTheory Matrix Polynomial
open UV.MarkedRoot.OrderedAction
open scoped ComplexConjugate

namespace UV.ExpandedFredholm

def maxwellWickCovariance (p q : MaxwellMomentum) (μ ν : Fin 4) : ℂ :=
  if p = -q then
    ((maxwellTransverseEntry p μ ν / ‖maxwellMomentum p‖ ^ 2 : ℝ) : ℂ)
  else 0

def maxwellFiniteVertex {ι : Type*} (p : ι → MaxwellMomentum)
    (c : ι → Fin 4 → ℂ) (ω : MaxwellGaussianSample) (i : ι) : ℂ :=
  ∑ μ, c i μ * maxwellGaussianCoefficient (p i) μ ω

def maxwellFiniteVertexWick {ι : Type*} [Fintype ι]
    (p : ι → MaxwellMomentum) (c : ι → Fin 4 → ℂ) : ℂ := by
  classical
  exact ∑ μ : ι → Fin 4, (∏ i, c i (μ i)) *
    pairingSum (fun i j => maxwellWickCovariance (p i) (p j) (μ i) (μ j))
      (Finset.univ.toList : List ι)

/-- A full product of physical linear vertices, with all repeated
Fourier labels left in the same Gaussian law. -/
theorem maxwell_finite_vertex_product_wick {ι : Type*} [Fintype ι]
    (p : ι → MaxwellMomentum) (c : ι → Fin 4 → ℂ) :
    Integrable (fun ω => ∏ i, maxwellFiniteVertex p c ω i) maxwellGaussianMeasure ∧
      (∫ ω, ∏ i, maxwellFiniteVertex p c ω i ∂maxwellGaussianMeasure) =
        maxwellFiniteVertexWick p c := by
  classical
  have hw (μ : ι → Fin 4) :
      Integrable (fun ω => ∏ i, maxwellGaussianCoefficient (p i) (μ i) ω)
          maxwellGaussianMeasure ∧
        (∫ ω, ∏ i, maxwellGaussianCoefficient (p i) (μ i) ω
          ∂maxwellGaussianMeasure) =
          pairingSum (fun i j => maxwellWickCovariance (p i) (p j) (μ i) (μ j))
            (Finset.univ.toList : List ι) := by
    simpa only [Finset.prod_map_toList, maxwellWickCovariance] using
      maxwell_gaussian_coefficient_word_wick p μ (Finset.univ.toList : List ι)
  let f := fun (μ : ι → Fin 4) (ω : MaxwellGaussianSample) =>
    (∏ i, c i (μ i)) * ∏ i, maxwellGaussianCoefficient (p i) (μ i) ω
  have hi (μ : ι → Fin 4) : Integrable (f μ) maxwellGaussianMeasure :=
    (hw μ).1.const_mul _
  have he : (fun ω => ∏ i, maxwellFiniteVertex p c ω i) =
      fun ω => ∑ μ : ι → Fin 4, f μ ω := by
    funext ω
    simp only [maxwellFiniteVertex, Fintype.prod_sum, Finset.prod_mul_distrib, f]
  rw [he]
  refine ⟨integrable_finset_sum _ (fun μ _ => hi μ), ?_⟩
  rw [integral_finset_sum _ (fun μ _ => hi μ)]
  exact Finset.sum_congr rfl fun μ _ =>
    (integral_const_mul _ _).trans (congrArg (_ * ·) (hw μ).2)

theorem maxwell_finite_vertex_wick_scale {ι : Type*} [Fintype ι]
    (p : ι → MaxwellMomentum) (c : ι → Fin 4 → ℂ) (z : ℂ) :
    maxwellFiniteVertexWick p (fun i μ => z * c i μ) =
      z ^ Fintype.card ι * maxwellFiniteVertexWick p c := by
  classical
  simp only [maxwellFiniteVertexWick, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.mul_sum, mul_assoc]

def maxwellFiniteAffineMatrix {ι : Type*} (B : Matrix ι ι ℂ)
    (p : ι → ι → MaxwellMomentum) (c : ι → ι → Fin 4 → ℂ)
    (ω : MaxwellGaussianSample) : Matrix ι ι ℂ :=
  fun i j => B i j + maxwellFiniteVertex (p i) (c i) ω j

def maxwellFiniteDetWick {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (p : ι → ι → MaxwellMomentum)
    (c : ι → ι → Fin 4 → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ∑ t : Finset ι,
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ tᶜ, B (σ i) i) *
      maxwellFiniteVertexWick (fun i : t => p (σ i) i)
        (fun i : t => c (σ i) i)

/-- Exact finite affine determinant expansion. This applies to a
bordered source matrix as well as a closed charged determinant. -/
theorem maxwell_finite_affine_determinant_wick {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (p : ι → ι → MaxwellMomentum) (c : ι → ι → Fin 4 → ℂ) :
    Integrable (fun ω => (maxwellFiniteAffineMatrix B p c ω).det)
        maxwellGaussianMeasure ∧
      (∫ ω, (maxwellFiniteAffineMatrix B p c ω).det ∂maxwellGaussianMeasure) =
        maxwellFiniteDetWick B p c := by
  classical
  let K := fun (σ : Equiv.Perm ι) (t : Finset ι) =>
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i ∈ tᶜ, B (σ i) i)
  let V := fun (σ : Equiv.Perm ι) (t : Finset ι) (ω : MaxwellGaussianSample) =>
    ∏ i : t, maxwellFiniteVertex (fun j : t => p (σ j) j)
      (fun j : t => c (σ j) j) ω i
  have hw (σ : Equiv.Perm ι) (t : Finset ι) :=
    maxwell_finite_vertex_product_wick (fun i : t => p (σ i) i)
      (fun i : t => c (σ i) i)
  have hi (σ : Equiv.Perm ι) (t : Finset ι) :
      Integrable (fun ω => K σ t * V σ t ω) maxwellGaussianMeasure :=
    (hw σ t).1.const_mul _
  have he : (fun ω => (maxwellFiniteAffineMatrix B p c ω).det) =
      fun ω => ∑ σ : Equiv.Perm ι, ∑ t : Finset ι, K σ t * V σ t ω := by
    funext ω
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    simp only [maxwellFiniteAffineMatrix]
    conv_lhs => arg 2; arg 2; ext i; rw [add_comm]
    rw [Fintype.prod_add, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [K, V, maxwellFiniteVertex]
    rw [Finset.prod_coe_sort t (fun i : ι => ∑ μ, c (σ i) i μ * maxwellGaussianCoefficient (p (σ i) i) μ ω)]
    ring
  rw [he]
  refine ⟨integrable_finset_sum _ (fun σ _ =>
    integrable_finset_sum _ (fun t _ => hi σ t)), ?_⟩
  rw [integral_finset_sum _ (fun σ _ =>
    integrable_finset_sum _ (fun t _ => hi σ t))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finset_sum _ (fun t _ => hi σ t)]
  exact Finset.sum_congr rfl fun t _ =>
    (integral_const_mul _ _).trans (congrArg (K σ t * ·) (hw σ t).2)

def maxwellFiniteLinearMatrix {ι : Type*}
    (p : ι → ι → MaxwellMomentum) (c : ι → ι → Fin 4 → ℂ)
    (ω : MaxwellGaussianSample) : Matrix ι ι ℂ :=
  fun i j => maxwellFiniteVertex (p i) (c i) ω j

def maxwellFiniteLinearDetWick {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ι → MaxwellMomentum) (c : ι → ι → Fin 4 → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    maxwellFiniteVertexWick (fun i => p (σ i) i) (fun i => c (σ i) i)

theorem maxwell_finite_linear_determinant_wick {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (p : ι → ι → MaxwellMomentum) (c : ι → ι → Fin 4 → ℂ) :
    Integrable (fun ω => (maxwellFiniteLinearMatrix p c ω).det) maxwellGaussianMeasure ∧
      (∫ ω, (maxwellFiniteLinearMatrix p c ω).det ∂maxwellGaussianMeasure) =
        maxwellFiniteLinearDetWick p c := by
  classical
  let f := fun (σ : Equiv.Perm ι) (ω : MaxwellGaussianSample) =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, maxwellFiniteVertex (fun j => p (σ j) j) (fun j => c (σ j) j) ω i
  have hw (σ : Equiv.Perm ι) :=
    maxwell_finite_vertex_product_wick (fun i => p (σ i) i) (fun i => c (σ i) i)
  have hi (σ : Equiv.Perm ι) : Integrable (f σ) maxwellGaussianMeasure :=
    (hw σ).1.const_mul _
  have he : (fun ω => (maxwellFiniteLinearMatrix p c ω).det) =
      fun ω => ∑ σ : Equiv.Perm ι, f σ ω := by
    funext ω
    exact Matrix.det_apply' _
  rw [he]
  refine ⟨integrable_finset_sum _ (fun σ _ => hi σ), ?_⟩
  rw [integral_finset_sum _ (fun σ _ => hi σ)]
  exact Finset.sum_congr rfl fun σ _ =>
    (integral_const_mul _ _).trans (congrArg (_ * ·) (hw σ).2)

/-- The unrestricted ordered-index Wick expansion has the exact 1/n!
factor. Repeated charged labels are included: their determinant sums
vanish by alternation before expectation, not by deleting contractions. -/
theorem maxwell_finite_linear_minor_wick_ordered {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (p : ι → ι → MaxwellMomentum) (c : ι → ι → Fin 4 → ℂ) (n : ℕ) :
    (∑ t : Finset ι, if t.card = n then
      maxwellFiniteLinearDetWick (fun i j : t => p i j) (fun i j : t => c i j)
      else 0) =
      (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → ι,
        maxwellFiniteLinearDetWick (fun i j => p (q i) (q j))
          (fun i j => c (q i) (q j)) := by
  classical
  let F := fun (t : Finset ι) (ω : MaxwellGaussianSample) =>
    if t.card = n then
      (maxwellFiniteLinearMatrix (fun i j : t => p i j)
        (fun i j : t => c i j) ω).det else 0
  let G := fun (q : Fin n → ι) (ω : MaxwellGaussianSample) =>
    (maxwellFiniteLinearMatrix (fun i j => p (q i) (q j))
      (fun i j => c (q i) (q j)) ω).det
  have ht (t : Finset ι) := maxwell_finite_linear_determinant_wick
    (fun i j : t => p i j) (fun i j : t => c i j)
  have hq (q : Fin n → ι) := maxwell_finite_linear_determinant_wick
    (fun i j => p (q i) (q j)) (fun i j => c (q i) (q j))
  have hF (t : Finset ι) : Integrable (F t) maxwellGaussianMeasure := by
    by_cases h : t.card = n
    · simpa only [F, if_pos h] using (ht t).1
    · simpa only [F, if_neg h] using
        (integrable_zero _ _ _ : Integrable (fun _ : MaxwellGaussianSample => (0 : ℂ))
          maxwellGaussianMeasure)
  have hFe (t : Finset ι) :
      (∫ ω, F t ω ∂maxwellGaussianMeasure) =
        if t.card = n then
          maxwellFiniteLinearDetWick (fun i j : t => p i j) (fun i j : t => c i j)
        else 0 := by
    by_cases h : t.card = n
    · simpa only [F, if_pos h] using (ht t).2
    · simp only [F, if_neg h, integral_zero]
  have he : (fun ω => ∑ t : Finset ι, F t ω) =
      fun ω => (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → ι, G q ω := by
    funext ω
    exact UV.DeterminantOrderings.principal_minor_sum_eq_ordered_tuples
      (maxwellFiniteLinearMatrix p c ω) n
  calc
    _ = ∫ ω, ∑ t : Finset ι, F t ω ∂maxwellGaussianMeasure := by
      rw [integral_finset_sum _ (fun t _ => hF t)]
      exact Finset.sum_congr rfl fun t _ => (hFe t).symm
    _ = ∫ ω, (n.factorial : ℂ)⁻¹ * ∑ q : Fin n → ι, G q ω
        ∂maxwellGaussianMeasure := congrArg (fun f => ∫ ω, f ω ∂maxwellGaussianMeasure) he
    _ = _ := by
      rw [integral_const_mul, integral_finset_sum _ (fun q _ => (hq q).1)]
      congr 1
      exact Finset.sum_congr rfl fun q _ => (hq q).2

def maxwellDiracVertexCoefficient (m L : ℝ)
    (i j : MaxwellMomentum × Fin 4) (μ : Fin 4) : ℂ :=
  ((maxwellPoisson L i.1 * maxwellPoisson L j.1 : ℝ) : ℂ) *
    (freeDiracPropagator m (maxwellMomentum i.1) * euclideanGamma μ) i.2 j.2

def maxwellDiracFiniteGraphSum (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) : ℂ :=
  ∑ t : Finset s, maxwellFiniteLinearDetWick
    (fun i j : t => i.val.val.1 - j.val.val.1)
    (fun i j : t => fun μ => (Complex.I * z) *
      maxwellDiracVertexCoefficient m L i.val j.val μ)

/-- One polynomial records every electromagnetic order of the full
finite closed source, including its actual permutation and Wick factors. -/
def maxwellDiracFiniteGraphPolynomial (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) : ℂ[X] :=
  ∑ t : Finset s, ∑ σ : Equiv.Perm t,
    Polynomial.monomial t.card
      (Complex.I ^ t.card *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          maxwellFiniteVertexWick (fun i : t => (σ i).val.val.1 - i.val.val.1)
            (fun i : t => maxwellDiracVertexCoefficient m L (σ i).val i.val)))

theorem maxwell_dirac_finite_graph_polynomial_eval (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) :
    (maxwellDiracFiniteGraphPolynomial m L s).eval z =
      maxwellDiracFiniteGraphSum m L s z := by
  classical
  simp only [maxwellDiracFiniteGraphPolynomial, Polynomial.eval_finset_sum,
    Polynomial.eval_monomial, maxwellDiracFiniteGraphSum, maxwellFiniteLinearDetWick]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro σ _
  rw [maxwell_finite_vertex_wick_scale]
  simp only [Fintype.card_coe, mul_pow]
  ring

/-- The degree-n coefficient is explicitly the sum over exactly n
selected interaction positions. Coincident photon labels retain all
positional pairings inside maxwellFiniteVertexWick. -/
theorem maxwell_dirac_finite_graph_polynomial_coeff (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) (n : ℕ) :
    (maxwellDiracFiniteGraphPolynomial m L s).coeff n =
      ∑ t : Finset s, ∑ σ : Equiv.Perm t,
        if t.card = n then
          Complex.I ^ t.card *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) *
              maxwellFiniteVertexWick (fun i : t => (σ i).val.val.1 - i.val.val.1)
                (fun i : t => maxwellDiracVertexCoefficient m L (σ i).val i.val))
        else 0 := by
  simp only [maxwellDiracFiniteGraphPolynomial, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]

/-- The literal partition coefficient in the standard ordered charged
index expansion. All tuples, including repeated Fourier-spin labels,
are present with their proved factorial multiplicity. -/
theorem maxwell_dirac_finite_graph_coefficient_ordered (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) (n : ℕ) :
    (maxwellDiracFiniteGraphPolynomial m L s).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ q : Fin n → s, maxwellFiniteLinearDetWick
          (fun i j => (q i).val.1 - (q j).val.1)
          (fun i j => maxwellDiracVertexCoefficient m L (q i) (q j)) := by
  classical
  have hm : (maxwellDiracFiniteGraphPolynomial m L s).coeff n =
      Complex.I ^ n * ∑ t : Finset s, if t.card = n then
        maxwellFiniteLinearDetWick
          (fun i j : t => i.val.val.1 - j.val.val.1)
          (fun i j : t => maxwellDiracVertexCoefficient m L i.val j.val) else 0 := by
    rw [maxwell_dirac_finite_graph_polynomial_coeff, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t.card = n
    · simp [ht, maxwellFiniteLinearDetWick, Finset.mul_sum]
    · simp only [if_neg ht, Finset.sum_const_zero, mul_zero]
  rw [hm, maxwell_finite_linear_minor_wick_ordered
    (fun i j : s => i.val.1 - j.val.1) (fun i j : s => maxwellDiracVertexCoefficient m L i j) n]
  exact (mul_assoc _ _ _).symm

/-- The finite graph expression equals the expectation of the actual
operator compression, not a separately stipulated matrix source. -/
theorem maxwell_dirac_finite_graph_identity {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (s : Finset (MaxwellMomentum × Fin 4)) (z : ℂ) :
    Integrable (fun ω => maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z)
        maxwellGaussianMeasure ∧
      (∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z
        ∂maxwellGaussianMeasure) = maxwellDiracFiniteGraphSum m L s z := by
  let p := fun i j : s => i.val.1 - j.val.1
  let c := fun i j : s => fun μ => (Complex.I * z) *
    maxwellDiracVertexCoefficient m L i j μ
  have ht (t : Finset s) := maxwell_finite_linear_determinant_wick
    (fun i j : t => p i j) (fun i j : t => c i j)
  have hprincipal : (fun ω => (1 + maxwellFiniteLinearMatrix p c ω).det) =
      fun ω => ∑ t : Finset s,
        (maxwellFiniteLinearMatrix (fun i j : t => p i j) (fun i j : t => c i j) ω).det := by
    funext ω
    exact SectorPlane.schur_det_principal_minors _
  have h : Integrable (fun ω => (1 + maxwellFiniteLinearMatrix p c ω).det)
        maxwellGaussianMeasure ∧
      (∫ ω, (1 + maxwellFiniteLinearMatrix p c ω).det ∂maxwellGaussianMeasure) =
        maxwellDiracFiniteGraphSum m L s z := by
    rw [hprincipal]
    refine ⟨integrable_finset_sum _ (fun t _ => (ht t).1), ?_⟩
    rw [integral_finset_sum _ (fun t _ => (ht t).1)]
    exact Finset.sum_congr rfl fun t _ => (ht t).2
  have he : (fun ω => maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω) s z)
      =ᵐ[maxwellGaussianMeasure]
      (fun ω => (1 + maxwellFiniteLinearMatrix p c ω).det) := by
    filter_upwards [maxwell_gaussian_seed_transverse_coordinates hL] with ω hω
    unfold maxwellDiracCutoffDet
    congr 1
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      maxwell_dirac_cutoff_matrix_apply hm hL]
    simp only [Matrix.add_apply, maxwellFiniteLinearMatrix, maxwellFiniteVertex, c, p,
      maxwellDiracVertexCoefficient, hω, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro μ _
    ring
  exact ⟨h.1.congr he.symm, (integral_congr_ae he).trans h.2⟩

/-- The exact finite graph expressions have the same fixed-charge limit
as the original ordinary Fredholm partition. Coefficientwise graph
summability requires the separate charged-routing majorant. -/
theorem maxwell_dirac_finite_graph_sum_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (z : ℂ) :
    Filter.Tendsto (fun s => maxwellDiracFiniteGraphSum m L s z) Filter.atTop
      (nhds (maxwellTransversePartition hm hL z)) := by
  exact (maxwell_dirac_cutoff_expectation_tendsto hm hL z).congr
    (fun s => (maxwell_dirac_finite_graph_identity hm hL s z).2)

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Finite Maxwell graph audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_finite_vertex_product_wick,
    `UV.ExpandedFredholm.maxwell_finite_affine_determinant_wick,
    `UV.ExpandedFredholm.maxwell_finite_linear_determinant_wick,
    `UV.ExpandedFredholm.maxwell_finite_linear_minor_wick_ordered,
    `UV.ExpandedFredholm.maxwell_dirac_finite_graph_polynomial_eval,
    `UV.ExpandedFredholm.maxwell_dirac_finite_graph_polynomial_coeff,
    `UV.ExpandedFredholm.maxwell_dirac_finite_graph_coefficient_ordered,
    `UV.ExpandedFredholm.maxwell_dirac_finite_graph_identity,
    `UV.ExpandedFredholm.maxwell_dirac_finite_graph_sum_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing finite Maxwell graph root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved finite Maxwell graph axiom {dependency}"
  Lean.logInfo m!"Finite Maxwell graph roots passed: {roots.size}"
  Lean.logInfo m!"Finite Maxwell graph namespace audit passed: {names.length}"
  Lean.logInfo m!"Finite Maxwell graph transitive axioms: {state.axioms.toList}"
