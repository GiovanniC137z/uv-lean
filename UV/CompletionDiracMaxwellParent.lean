import UV.CompletionDiracParentNormalization
import UV.CompletionDiracMaxwellCutoff
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Filter.AtTopBot.Finset
import Lean.Util.CollectAxioms

/-! The actual Maxwell parent at a finite Fourier carrier cutoff.

Every retained momentum carries all four spin components. The normal
readout is the literal Poisson diagonal, and the photon matrix contains
the unsmoothed transverse Fourier coefficient. The free block inverse is
proved from the explicit Dirac symbols. Its multiplication into the two
Poisson end factors gives the previously constructed Fourier compression.

The only normal-regulator premise below is the stipulated matrix limit
`C H⁻¹ J → P_L`. The hidden dimension may vary. The conclusion is the
once-normalized parent determinant, with a polynomial bordered version
that is valid even at a zero of the interacting determinant.
-/

noncomputable section
open MeasureTheory Filter Matrix
open scoped Topology ComplexConjugate

namespace UV.ExpandedFredholm

abbrev MaxwellParentIndex (s : Finset MaxwellMomentum) := Fin 4 × s

def maxwellFullSpinCutoff (s : Finset MaxwellMomentum) :
    Finset (MaxwellMomentum × Fin 4) := s.product Finset.univ

/-- The block-matrix order is spin, then momentum; the Hilbert basis
order is momentum, then spin. This equivalence also records membership. -/
def maxwellParentCutoffEquiv (s : Finset MaxwellMomentum) :
    MaxwellParentIndex s ≃ ↥(maxwellFullSpinCutoff s) where
  toFun i := ⟨(i.2.val, i.1), Finset.mem_product.mpr
    ⟨i.2.property, Finset.mem_univ _⟩⟩
  invFun j := (j.val.2, ⟨j.val.1, (Finset.mem_product.mp j.property).1⟩)
  left_inv i := by cases i; rfl
  right_inv j := by apply Subtype.ext; rfl

def maxwellParentFree (m : ℝ) (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  Matrix.blockDiagonal (fun k : s => freeDiracSymbol m (maxwellMomentum k.val))

def maxwellParentFreeInverse (m : ℝ) (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  Matrix.blockDiagonal (fun k : s => freeDiracPropagator m (maxwellMomentum k.val))

def maxwellParentPoisson (L : ℝ) (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  Matrix.diagonal (fun i : MaxwellParentIndex s => (maxwellPoisson L i.2.val : ℂ))

def maxwellParentPhoton (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) :
    Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ :=
  fun i j => ∑ μ : Fin 4,
    maxwellTransverseCoefficientMap L (i.2.val - j.2.val) μ x * euclideanGamma μ i.1 j.1

theorem maxwell_parent_free_mul_inverse {m : ℝ} (hm : 0 < m)
    (s : Finset MaxwellMomentum) :
    maxwellParentFree m s * maxwellParentFreeInverse m s = 1 := by
  unfold maxwellParentFree maxwellParentFreeInverse
  rw [← Matrix.blockDiagonal_mul]
  simp only [freeDiracSymbol_mul_propagator hm]
  exact Matrix.blockDiagonal_one

theorem maxwell_parent_inverse_mul_free {m : ℝ} (hm : 0 < m)
    (s : Finset MaxwellMomentum) :
    maxwellParentFreeInverse m s * maxwellParentFree m s = 1 := by
  unfold maxwellParentFree maxwellParentFreeInverse
  rw [← Matrix.blockDiagonal_mul]
  simp only [freeDiracPropagator_mul_symbol hm]
  exact Matrix.blockDiagonal_one

theorem maxwell_parent_free_det_ne_zero {m : ℝ} (hm : 0 < m)
    (s : Finset MaxwellMomentum) : (maxwellParentFree m s).det ≠ 0 := by
  have h := congrArg Matrix.det (maxwell_parent_free_mul_inverse hm s)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul_eq_one h

theorem maxwell_parent_poisson_adjoint (L : ℝ) (s : Finset MaxwellMomentum) :
    (maxwellParentPoisson L s)ᴴ = maxwellParentPoisson L s := by
  simp only [maxwellParentPoisson, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal _

theorem maxwell_parent_inverse_mul_apply (m : ℝ) (s : Finset MaxwellMomentum)
    (M : Matrix (MaxwellParentIndex s) (MaxwellParentIndex s) ℂ)
    (i j : MaxwellParentIndex s) :
    (maxwellParentFreeInverse m s * M) i j =
      ∑ a : Fin 4, freeDiracPropagator m (maxwellMomentum i.2.val) i.1 a *
        M (a, i.2) j := by
  classical
  simp only [Matrix.mul_apply, maxwellParentFreeInverse, Matrix.blockDiagonal_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  simp

theorem maxwell_parent_poisson_photon_apply (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ) (i j : MaxwellParentIndex s) :
    ((maxwellParentPoisson L s)ᴴ * ((Complex.I * z) • maxwellParentPhoton L x s) *
        maxwellParentPoisson L s) i j =
      (Complex.I * z) *
        ((maxwellPoisson L i.2.val * maxwellPoisson L j.2.val : ℝ) : ℂ) *
        ∑ μ : Fin 4, maxwellTransverseCoefficientMap L (i.2.val - j.2.val) μ x *
          euclideanGamma μ i.1 j.1 := by
  rw [maxwell_parent_poisson_adjoint]
  simp only [maxwellParentPoisson, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, maxwellParentPhoton, Complex.ofReal_mul]
  ring

/-- This equality computes the free inverse times the normal-reduced
interaction. It is not an assumption about the resulting source. -/
theorem maxwell_parent_interaction_apply (m L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ) (i j : MaxwellParentIndex s) :
    (maxwellParentFreeInverse m s *
        ((maxwellParentPoisson L s)ᴴ * ((Complex.I * z) • maxwellParentPhoton L x s) *
          maxwellParentPoisson L s)) i j =
      (Complex.I * z) *
        ((maxwellPoisson L i.2.val * maxwellPoisson L j.2.val : ℝ) : ℂ) *
        ∑ μ : Fin 4, maxwellTransverseCoefficientMap L (i.2.val - j.2.val) μ x *
          (freeDiracPropagator m (maxwellMomentum i.2.val) * euclideanGamma μ) i.1 j.1 := by
  rw [maxwell_parent_inverse_mul_apply]
  simp_rw [maxwell_parent_poisson_photon_apply L x s z]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The literal normal-reduced Maxwell interaction is the full-spin
Fourier compression, after the displayed equivalence of finite indices. -/
theorem maxwell_parent_interaction_eq_cutoff {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (z : ℂ) :
    maxwellParentFreeInverse m s *
        ((maxwellParentPoisson L s)ᴴ * ((Complex.I * z) • maxwellParentPhoton L x s) *
          maxwellParentPoisson L s) =
      (Complex.I * z) • (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
        (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s) := by
  ext i j
  rw [maxwell_parent_interaction_apply]
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, smul_eq_mul,
    maxwell_dirac_cutoff_matrix_apply hm hL, maxwellParentCutoffEquiv, mul_assoc]
  rfl

theorem maxwell_parent_relative_matrix_eq_cutoff {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ) :
    1 + maxwellParentFreeInverse m s *
        ((maxwellParentPoisson L s)ᴴ * ((Complex.I * z) • maxwellParentPhoton L x s) *
          maxwellParentPoisson L s) =
      (1 + (Complex.I * z) • maxwellDiracCutoffMatrix hm L x
        (maxwellFullSpinCutoff s)).submatrix
          (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s) := by
  rw [maxwell_parent_interaction_eq_cutoff hm hL]
  simp only [Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply,
    Matrix.submatrix_one_equiv]

theorem maxwell_parent_relative_det_eq_cutoff {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ) :
    (1 + maxwellParentFreeInverse m s *
        ((maxwellParentPoisson L s)ᴴ * ((Complex.I * z) • maxwellParentPhoton L x s) *
          maxwellParentPoisson L s)).det =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) z := by
  rw [maxwell_parent_relative_matrix_eq_cutoff hm hL, Matrix.det_submatrix_equiv_self]
  rfl

/-- The actual finite parent, when its readout is exactly the Poisson
diagonal, has the same single free normalization as the cutoff source. -/
theorem maxwell_normal_parent_relative {n : Type*} [Fintype n] [DecidableEq n]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ)
    (H : Matrix n n ℂ) (J : Matrix n (MaxwellParentIndex s) ℂ)
    (C : Matrix (MaxwellParentIndex s) n ℂ) (hH : IsUnit H.det)
    (hP : C * H⁻¹ * J = maxwellParentPoisson L s) :
    ChargedDirichlet.finiteBerezin (ChargedDirichlet.normalParentMatrix H J C
        ((Complex.I * z) • maxwellParentPhoton L x s) (maxwellParentFree m s)) /
      ChargedDirichlet.finiteBerezin (ChargedDirichlet.normalParentMatrix H J C
        0 (maxwellParentFree m s)) =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) z := by
  rw [ChargedDirichlet.normal_parent_relative_pencil H J C _ _
    (maxwellParentFreeInverse m s) hH (maxwell_parent_free_mul_inverse hm s), hP]
  exact maxwell_parent_relative_det_eq_cutoff hm hL x s z

/-- At fixed carrier cutoff, only the normal readout limit is assumed.
The parent/source determinant limit follows from the proved matrix identity. -/
theorem maxwell_normal_parent_pushforward {α : Type*} (f : Filter α)
    (N : α → Type*) [∀ a, Fintype (N a)] [∀ a, DecidableEq (N a)]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ)
    (H : ∀ a, Matrix (N a) (N a) ℂ)
    (J : ∀ a, Matrix (N a) (MaxwellParentIndex s) ℂ)
    (C : ∀ a, Matrix (MaxwellParentIndex s) (N a) ℂ)
    (hH : ∀ a, IsUnit (H a).det)
    (hP : Tendsto (fun a => C a * (H a)⁻¹ * J a) f (𝓝 (maxwellParentPoisson L s))) :
    Tendsto (fun a =>
      ChargedDirichlet.finiteBerezin (ChargedDirichlet.normalParentMatrix (H a) (J a) (C a)
          ((Complex.I * z) • maxwellParentPhoton L x s) (maxwellParentFree m s)) /
        ChargedDirichlet.finiteBerezin (ChargedDirichlet.normalParentMatrix (H a) (J a) (C a)
          0 (maxwellParentFree m s))) f
      (𝓝 (maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) z)) := by
  have h := ChargedDirichlet.normal_parent_relative_pushforward f N H J C
    ((Complex.I * z) • maxwellParentPhoton L x s)
    (maxwellParentFree m s) (maxwellParentFreeInverse m s) (maxwellParentPoisson L s)
    hH (maxwell_parent_free_mul_inverse hm s) hP
  rwa [maxwell_parent_relative_det_eq_cutoff hm hL] at h

/-- Polynomial charged endpoint source, expressed in the parent index
order. The final free propagator is retained in the upper-right block. -/
def maxwellParentBorderedCutoff {r : Type*} [Fintype r] [DecidableEq r]
    {m : ℝ} (hm : 0 < m) (L : ℝ) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ) : ℂ :=
  (Matrix.fromBlocks
    (1 + (Complex.I * z) •
      (maxwellDiracCutoffMatrix hm L x (maxwellFullSpinCutoff s)).submatrix
        (maxwellParentCutoffEquiv s) (maxwellParentCutoffEquiv s))
    (maxwellParentFreeInverse m s * Q) (-R) (0 : Matrix r r ℂ)).det

/-- Bordered normal pushforward uses the unsourced free denominator.
No invertibility assumption is imposed on the interacting cutoff. -/
theorem maxwell_normal_bordered_parent_pushforward {α r : Type*}
    [Fintype r] [DecidableEq r] (f : Filter α)
    (N : α → Type*) [∀ a, Fintype (N a)] [∀ a, DecidableEq (N a)]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (z : ℂ)
    (H : ∀ a, Matrix (N a) (N a) ℂ)
    (J : ∀ a, Matrix (N a) (MaxwellParentIndex s) ℂ)
    (C : ∀ a, Matrix (MaxwellParentIndex s) (N a) ℂ)
    (R : Matrix r (MaxwellParentIndex s) ℂ) (Q : Matrix (MaxwellParentIndex s) r ℂ)
    (hH : ∀ a, IsUnit (H a).det)
    (hP : Tendsto (fun a => C a * (H a)⁻¹ * J a) f (𝓝 (maxwellParentPoisson L s))) :
    Tendsto (fun a =>
      ChargedDirichlet.finiteBerezin (ChargedDirichlet.normalBorderedParent (H a) (J a) (C a)
          ((Complex.I * z) • maxwellParentPhoton L x s) (maxwellParentFree m s) R Q) /
        ChargedDirichlet.finiteBerezin (ChargedDirichlet.normalParentMatrix (H a) (J a) (C a)
          0 (maxwellParentFree m s))) f
      (𝓝 (maxwellParentBorderedCutoff hm L x s z R Q)) := by
  have h := ChargedDirichlet.normal_bordered_parent_pushforward f N H J C
    ((Complex.I * z) • maxwellParentPhoton L x s)
    (maxwellParentFree m s) (maxwellParentFreeInverse m s) (maxwellParentPoisson L s) R Q
    hH (maxwell_parent_free_mul_inverse hm s) hP
  rw [maxwell_parent_interaction_eq_cutoff hm hL] at h
  exact h

theorem maxwell_full_spin_cutoff_tendsto :
    Tendsto maxwellFullSpinCutoff atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun t => ?_
  filter_upwards [eventually_ge_atTop (t.image Prod.fst)] with s hs
  intro k hk
  exact Finset.mem_product.mpr
    ⟨hs (Finset.mem_image.mpr ⟨k, hk, rfl⟩), Finset.mem_univ _⟩

/-- Requiring all spin components at each momentum is a cofinal cutoff
choice for the same ordinary Fredholm determinant. -/
theorem maxwell_full_spin_cutoff_determinant_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace) (z : ℂ) :
    Tendsto (fun s => maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) z)
      atTop (𝓝 (maxwellTransverseDiracDet hm hL x z)) :=
  (maxwell_dirac_cutoff_tendsto hm hL x z).comp maxwell_full_spin_cutoff_tendsto

theorem maxwell_full_spin_cutoff_expectation_tendsto {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (z : ℂ) :
    Tendsto (fun s => ∫ ω, maxwellDiracCutoffDet hm L (maxwellGaussianSeed L ω)
      (maxwellFullSpinCutoff s) z ∂maxwellGaussianMeasure) atTop
      (𝓝 (maxwellTransversePartition hm hL z)) :=
  (maxwell_dirac_cutoff_expectation_tendsto hm hL z).comp maxwell_full_spin_cutoff_tendsto

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Maxwell parent audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_parent_free_mul_inverse,
    `UV.ExpandedFredholm.maxwell_parent_inverse_mul_free,
    `UV.ExpandedFredholm.maxwell_parent_free_det_ne_zero,
    `UV.ExpandedFredholm.maxwell_parent_interaction_apply,
    `UV.ExpandedFredholm.maxwell_parent_interaction_eq_cutoff,
    `UV.ExpandedFredholm.maxwell_parent_relative_det_eq_cutoff,
    `UV.ExpandedFredholm.maxwell_normal_parent_relative,
    `UV.ExpandedFredholm.maxwell_normal_parent_pushforward,
    `UV.ExpandedFredholm.maxwell_normal_bordered_parent_pushforward,
    `UV.ExpandedFredholm.maxwell_full_spin_cutoff_determinant_tendsto,
    `UV.ExpandedFredholm.maxwell_full_spin_cutoff_expectation_tendsto]
  for name in roots do
    unless env.contains name do throwError "Missing Maxwell parent root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedFredholm).isPrefixOf name || (`UV.ChargedDirichlet).isPrefixOf name ||
        (`UV.SectorPlane).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDirac" ||
        name.toString.startsWith "_private.UV.ExpandedFredholm" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Maxwell parent axiom {dependency}"
  Lean.logInfo m!"Maxwell parent roots passed: {roots.size}"
  Lean.logInfo m!"Maxwell parent namespace audit passed: {names.length}"
  Lean.logInfo m!"Maxwell parent transitive axioms: {state.axioms.toList}"
