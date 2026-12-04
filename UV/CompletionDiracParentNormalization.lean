import UV.ChargedDirichletElimination
import UV.ContinueOrderedTorusBerezin
import Lean.Util.CollectAxioms

/-! The once-normalized finite parent, including its charged endpoint source.

The denominator is the same zero-interaction, zero-source parent for every
background. The hidden determinant is evaluated before it is cancelled.
The bordered identity retains the closed charged determinant. These finite
identities do not assume convergence of a continuum source or of its graphs.
-/

noncomputable section
open Matrix
open scoped Matrix ComplexConjugate

namespace UV.ChargedDirichlet

variable {n b l r : Type*}
variable [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
variable [Fintype l] [Fintype r] [DecidableEq r]

/-- The actual top exterior coefficient, with an arbitrary finite index
type transported to the interleaved Berezin orientation. -/
def finiteBerezin {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) : ℂ :=
  SectorPlane.orderedBerezinIntegral (Fintype.card ι)
    (SectorPlane.orderedBerezinGaussian
      (M.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm))

theorem finite_berezin_eq_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : finiteBerezin M = M.det := by
  rw [finiteBerezin, SectorPlane.ordered_torus_berezin_gaussian]
  exact Matrix.det_submatrix_equiv_self (Fintype.equivFin ι).symm M

def normalParentMatrix (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ) :
    Matrix (b ⊕ (n ⊕ n)) (b ⊕ (n ⊕ n)) ℂ :=
  fromBlocks D (fromCols 0 (-Jᴴ)) (fromRows 0 (-J)) (hidden H (Cᴴ * V * C))

def normalFreeFactor (H : Matrix n n ℂ) : ℂ :=
  (-1 : ℂ) ^ Fintype.card n * (Complex.normSq H.det : ℂ)

theorem normal_free_factor_ne_zero (H : Matrix n n ℂ) (hH : IsUnit H.det) :
    normalFreeFactor H ≠ 0 := by
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  exact Complex.ofReal_ne_zero.mpr
    (fun h => hH.ne_zero (Complex.normSq_eq_zero.mp h))

theorem normal_parent_berezin (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (hH : IsUnit H.det) :
    finiteBerezin (normalParentMatrix H J C V D) =
      normalFreeFactor H * (D + (C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J)).det := by
  rw [finite_berezin_eq_det]
  exact parent_determinant H J C V D hH

theorem normal_parent_free_berezin (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (D : Matrix b b ℂ) (hH : IsUnit H.det) :
    finiteBerezin (normalParentMatrix H J C 0 D) = normalFreeFactor H * D.det := by
  simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero] using
    normal_parent_berezin H J C 0 D hH

/-- One free normalization removes precisely the field-independent
normal determinant. No division by the interacting determinant occurs. -/
theorem normal_parent_relative (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (hH : IsUnit H.det) :
    finiteBerezin (normalParentMatrix H J C V D) /
        finiteBerezin (normalParentMatrix H J C 0 D) =
      (D + (C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J)).det / D.det := by
  rw [normal_parent_berezin H J C V D hH, normal_parent_free_berezin H J C D hH]
  exact mul_div_mul_left _ _ (normal_free_factor_ne_zero H hH)

/-- The reduced determinant divided by the free determinant is the
ordinary determinant of the relative affine pencil. -/
theorem relative_matrix_determinant (D S W : Matrix b b ℂ)
    (hDS : D * S = 1) :
    (D + W).det / D.det = (1 + S * W).det := by
  have hd : D.det ≠ 0 := by
    have h := congrArg Matrix.det hDS
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hfactor : D + W = D * (1 + S * W) := by
    rw [mul_add, Matrix.mul_one, ← mul_assoc, hDS, Matrix.one_mul]
  rw [hfactor, Matrix.det_mul, mul_div_cancel_left₀ _ hd]

theorem normal_parent_relative_pencil (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D S : Matrix b b ℂ)
    (hH : IsUnit H.det) (hDS : D * S = 1) :
    finiteBerezin (normalParentMatrix H J C V D) /
        finiteBerezin (normalParentMatrix H J C 0 D) =
      (1 + S * ((C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J))).det := by
  rw [normal_parent_relative H J C V D hH]
  exact relative_matrix_determinant D S _ hDS

/-- Add source generators only to the retained boundary. The hidden
variables are integrated in the same finite exterior algebra. -/
def normalBorderedParent (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) :
    Matrix ((b ⊕ r) ⊕ (n ⊕ n)) ((b ⊕ r) ⊕ (n ⊕ n)) ℂ :=
  normalParentMatrix H (fromCols J 0) C V (fromBlocks D Q (-R) 0)

theorem normal_bordered_parent_berezin (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) (hH : IsUnit H.det) :
    finiteBerezin (normalBorderedParent H J C V D R Q) =
      normalFreeFactor H *
        (fromBlocks (D + (C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J)) Q (-R) 0).det := by
  rw [normalBorderedParent, normal_parent_berezin _ _ _ _ _ hH]
  congr 2
  simp only [Matrix.mul_fromCols, Matrix.mul_zero,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromRows_mul, Matrix.zero_mul]
  ext i j
  cases i <;> cases j <;> simp

/-- The sourced numerator uses the unsourced free denominator, even
when the interacting boundary determinant vanishes. -/
theorem normal_bordered_parent_relative (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) (hH : IsUnit H.det) :
    finiteBerezin (normalBorderedParent H J C V D R Q) /
        finiteBerezin (normalParentMatrix H J C 0 D) =
      (fromBlocks (D + (C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J)) Q (-R) 0).det /
        D.det := by
  rw [normal_bordered_parent_berezin H J C V D R Q hH,
    normal_parent_free_berezin H J C D hH]
  exact mul_div_mul_left _ _ (normal_free_factor_ne_zero H hH)

theorem relative_bordered_determinant (D S W : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) (hDS : D * S = 1) :
    (fromBlocks (D + W) Q (-R) 0).det / D.det =
      (fromBlocks (1 + S * W) (S * Q) (-R) 0).det := by
  have hd : D.det ≠ 0 := by
    have h := congrArg Matrix.det hDS
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hfactor : fromBlocks (D + W) Q (-R) (0 : Matrix r r ℂ) =
      fromBlocks D 0 0 (1 : Matrix r r ℂ) *
        fromBlocks (1 + S * W) (S * Q) (-R) 0 := by
    simp only [Matrix.fromBlocks_multiply, mul_add, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add,
      ← mul_assoc, hDS]
    rw [← Matrix.mul_assoc D S Q, hDS, Matrix.one_mul]
  rw [hfactor, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one, mul_div_cancel_left₀ _ hd]

/-- The exact finite endpoint source retains its closed determinant,
with the ordinary free inverse on the final charged endpoint. -/
theorem normal_bordered_parent_endpoints (H : Matrix n n ℂ) (J : Matrix n b ℂ)
    (C : Matrix l n ℂ) (V : Matrix l l ℂ) (D S : Matrix b b ℂ)
    (R : Matrix r b ℂ) (Q : Matrix b r ℂ) (hH : IsUnit H.det)
    (hDS : D * S = 1)
    (hu : IsUnit (1 + S * ((C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J)))) :
    finiteBerezin (normalBorderedParent H J C V D R Q) /
        finiteBerezin (normalParentMatrix H J C 0 D) =
      (1 + S * ((C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J))).det *
        (R * ((1 + S * ((C * H⁻¹ * J)ᴴ * V * (C * H⁻¹ * J)))⁻¹ * S) * Q).det := by
  rw [normal_bordered_parent_relative H J C V D R Q hH,
    relative_bordered_determinant D S _ R Q hDS]
  exact SectorPlane.ordered_torus_cutoff_endpoint_minor S _ R Q hu

/-- At fixed carrier dimension the stipulated normal readout limit
passes through the actual once-normalized parent. The number of hidden
normal variables may vary with the regulator. -/
theorem normal_parent_relative_pushforward {α : Type*} (f : Filter α)
    (N : α → Type*) [∀ a, Fintype (N a)] [∀ a, DecidableEq (N a)]
    (H : ∀ a, Matrix (N a) (N a) ℂ) (J : ∀ a, Matrix (N a) b ℂ)
    (C : ∀ a, Matrix l (N a) ℂ) (V : Matrix l l ℂ) (D S : Matrix b b ℂ)
    (P : Matrix l b ℂ) (hH : ∀ a, IsUnit (H a).det) (hDS : D * S = 1)
    (hP : Filter.Tendsto (fun a => C a * (H a)⁻¹ * J a) f (nhds P)) :
    Filter.Tendsto (fun a =>
      finiteBerezin (normalParentMatrix (H a) (J a) (C a) V D) /
        finiteBerezin (normalParentMatrix (H a) (J a) (C a) 0 D)) f
      (nhds ((1 + S * (Pᴴ * V * P)).det)) := by
  have hc : Continuous (fun T : Matrix l b ℂ => (1 + S * (Tᴴ * V * T)).det) := by
    fun_prop
  exact (hc.continuousAt.tendsto.comp hP).congr (fun a =>
    (normal_parent_relative_pencil (H a) (J a) (C a) V D S (hH a) hDS).symm)

/-- The same normal limit for a full bordered charged source. Its
polynomial form does not require an interacting inverse. -/
theorem normal_bordered_parent_pushforward {α : Type*} (f : Filter α)
    (N : α → Type*) [∀ a, Fintype (N a)] [∀ a, DecidableEq (N a)]
    (H : ∀ a, Matrix (N a) (N a) ℂ) (J : ∀ a, Matrix (N a) b ℂ)
    (C : ∀ a, Matrix l (N a) ℂ) (V : Matrix l l ℂ) (D S : Matrix b b ℂ)
    (P : Matrix l b ℂ) (R : Matrix r b ℂ) (Q : Matrix b r ℂ)
    (hH : ∀ a, IsUnit (H a).det) (hDS : D * S = 1)
    (hP : Filter.Tendsto (fun a => C a * (H a)⁻¹ * J a) f (nhds P)) :
    Filter.Tendsto (fun a =>
      finiteBerezin (normalBorderedParent (H a) (J a) (C a) V D R Q) /
        finiteBerezin (normalParentMatrix (H a) (J a) (C a) 0 D)) f
      (nhds ((fromBlocks (1 + S * (Pᴴ * V * P)) (S * Q) (-R) 0).det)) := by
  have hc : Continuous (fun T : Matrix l b ℂ =>
      (fromBlocks (1 + S * (Tᴴ * V * T)) (S * Q) (-R) (0 : Matrix r r ℂ)).det) := by
    fun_prop
  apply (hc.continuousAt.tendsto.comp hP).congr
  intro a
  rw [normal_bordered_parent_relative (H a) (J a) (C a) V D R Q (hH a),
    relative_bordered_determinant D S _ R Q hDS]
  rfl

end UV.ChargedDirichlet

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Parent normalization audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ChargedDirichlet.finite_berezin_eq_det,
    `UV.ChargedDirichlet.normal_parent_berezin,
    `UV.ChargedDirichlet.normal_parent_relative_pencil,
    `UV.ChargedDirichlet.normal_bordered_parent_relative,
    `UV.ChargedDirichlet.relative_bordered_determinant,
    `UV.ChargedDirichlet.normal_bordered_parent_endpoints,
    `UV.ChargedDirichlet.normal_parent_relative_pushforward,
    `UV.ChargedDirichlet.normal_bordered_parent_pushforward]
  for name in roots do
    unless env.contains name do throwError "Missing parent-source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ChargedDirichlet).isPrefixOf name || (`UV.SectorPlane).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDiracParentNormalization." then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved parent-source axiom {dependency}"
  Lean.logInfo m!"Parent-source roots passed: {roots.size}"
  Lean.logInfo m!"Parent-source namespace audit passed: {names.length}"
  Lean.logInfo m!"Parent-source transitive axioms: {state.axioms.toList}"
