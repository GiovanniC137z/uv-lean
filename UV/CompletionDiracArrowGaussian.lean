import UV.CompletionDiracArrowParentSymmetry
import Mathlib.RingTheory.Nilpotent.Exp

/-! The actual finite Grassmann exponential of the represented curvature.

The ordered Berezin Gaussian is identified with the nilpotent exponential
of its quadratic action. This closes the action-to-integrand step: the
determinant is evaluated from the exponential of the constructed arrow
curvature, rather than assigned to a matrix having the same coefficients.
-/

noncomputable section
open Matrix
open scoped BigOperators

namespace UV.DiracArrow

section Exponential

variable {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℚ M] [IsScalarTower ℚ ℂ M]

omit [Module ℚ M] [IsScalarTower ℚ ℂ M] in
theorem exterior_bilinear_commutes_generator (v w u : M) :
    Commute (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w) (ExteriorAlgebra.ι ℂ u) := by
  have hwu : ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ u =
      -(ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ w) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w u)
  have hvu : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ u =
      -(ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v u)
  change (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w) * ExteriorAlgebra.ι ℂ u = _
  rw [mul_assoc, hwu, mul_neg, ← mul_assoc, hvu, neg_mul, neg_neg, mul_assoc]

omit [Module ℚ M] [IsScalarTower ℚ ℂ M] in
theorem exterior_bilinears_commute (v w u z : M) :
    Commute (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w)
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) :=
  (exterior_bilinear_commutes_generator v w u).mul_right
    (exterior_bilinear_commutes_generator v w z)

omit [Module ℚ M] [IsScalarTower ℚ ℂ M] in
theorem exterior_bilinear_square_zero (v w : M) :
    (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w) ^ 2 = 0 := by
  have hwv : ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v =
      -(ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w v)
  calc
    _ = ExteriorAlgebra.ι ℂ v *
        (ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v) * ExteriorAlgebra.ι ℂ w := by
      simp only [pow_two, mul_assoc]
    _ = 0 := by
      rw [hwv]
      simp only [mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]

omit [Module ℚ M] [IsScalarTower ℚ ℂ M] in
theorem exterior_bilinear_sum_nilpotent {ι : Type*} [Fintype ι] (v w : ι → M) :
    IsNilpotent (∑ i, ExteriorAlgebra.ι ℂ (v i) * ExteriorAlgebra.ι ℂ (w i)) :=
  Commute.isNilpotent_sum (fun i _ => ⟨2, exterior_bilinear_square_zero (v i) (w i)⟩)
    (fun i j _ _ => exterior_bilinears_commute (v i) (w i) (v j) (w j))

theorem exterior_bilinear_exp (v w : M) :
    IsNilpotent.exp (ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w) =
      1 + ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w := by
  rw [IsNilpotent.exp_eq_sum (exterior_bilinear_square_zero v w)]
  simp [Finset.sum_range_succ]

/-- The usual finite Grassmann Gaussian factorization follows from
actual square-zero even bilinears and their pairwise commutation. -/
theorem exterior_bilinear_sum_exp : ∀ (n : ℕ) (v w : Fin n → M),
    IsNilpotent.exp (∑ i, ExteriorAlgebra.ι ℂ (v i) * ExteriorAlgebra.ι ℂ (w i)) =
      (List.ofFn (fun i => 1 + ExteriorAlgebra.ι ℂ (v i) * ExteriorAlgebra.ι ℂ (w i))).prod := by
  intro n
  induction n with
  | zero => intro v w; simp
  | succ n ih =>
    intro v w
    have hc : Commute (ExteriorAlgebra.ι ℂ (v 0) * ExteriorAlgebra.ι ℂ (w 0))
        (∑ i : Fin n, ExteriorAlgebra.ι ℂ (v i.succ) * ExteriorAlgebra.ι ℂ (w i.succ)) :=
      Commute.sum_right _ _ _ (fun i _ =>
        exterior_bilinears_commute (v 0) (w 0) (v i.succ) (w i.succ))
    rw [Fin.sum_univ_succ, IsNilpotent.exp_add_of_commute hc
      ⟨2, exterior_bilinear_square_zero (v 0) (w 0)⟩
      (exterior_bilinear_sum_nilpotent (fun i : Fin n => v i.succ) (fun i => w i.succ)),
      exterior_bilinear_exp, ih]
    simp only [List.ofFn_succ, List.prod_cons]

end Exponential

section Gaussian

variable {O : Type*} [Fintype O] [DecidableEq O]

def quadraticRow (D : Matrix O O ℂ) (i : O) : OwnerVector O :=
  ∑ j, D i j • columnVector O j

theorem quadratic_action_eq_rows (D : Matrix O O ℂ) :
    quadraticAction O D =
      ∑ i, ExteriorAlgebra.ι ℂ (barVector O i) * ExteriorAlgebra.ι ℂ (quadraticRow D i) := by
  simp only [quadraticAction, quadraticRow, map_sum, map_smul, Finset.mul_sum,
    mul_smul_comm, barGenerator, columnGenerator]

theorem quadratic_action_nilpotent (D : Matrix O O ℂ) :
    IsNilpotent (quadraticAction O D) := by
  rw [quadratic_action_eq_rows]
  exact exterior_bilinear_sum_nilpotent (barVector O) (quadraticRow D)

theorem quadratic_action_neg (D : Matrix O O ℂ) :
    quadraticAction O (-D) = -quadraticAction O D := by
  simp only [quadraticAction, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem ordered_gaussian_eq_exp_quadratic {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    SectorPlane.orderedBerezinGaussian D = IsNilpotent.exp (quadraticAction (Fin n) D) := by
  rw [quadratic_action_eq_rows, exterior_bilinear_sum_exp]
  have hb (i : Fin n) :
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 D) (.inl i) =
        barVector (Fin n) i := by
    funext j
    cases j <;> simp [barVector, Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hc (i : Fin n) :
      (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 D) (.inr i) =
        quadraticRow D i := by
    funext j
    cases j <;> simp [quadraticRow, columnVector, Matrix.fromBlocks, Pi.single_apply]
  change (List.ofFn (fun i : Fin n => 1 +
    ExteriorAlgebra.ι ℂ ((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 D) (.inl i)) *
    ExteriorAlgebra.ι ℂ ((Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 D) (.inr i)))).prod = _
  simp only [hb, hc]

theorem ordered_berezin_exp_quadratic {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) :
    SectorPlane.orderedBerezinIntegral n (IsNilpotent.exp (quadraticAction (Fin n) D)) = D.det := by
  rw [← ordered_gaussian_eq_exp_quadratic, SectorPlane.ordered_torus_berezin_gaussian]

variable {P : Type*} [Fintype P] [DecidableEq P]

def ownerReindex (e : P ≃ O) : OwnerAlgebra O →ₐ[ℂ] OwnerAlgebra P :=
  ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (Equiv.sumCongr e e))

omit [Fintype O] [Fintype P] in
theorem owner_reindex_bar (e : P ≃ O) (i : P) :
    ownerReindex e (barGenerator O (e i)) = barGenerator P i := by
  rw [ownerReindex, barGenerator, ExteriorAlgebra.map_apply_ι, barGenerator]
  congr 1
  funext j
  cases j with
  | inl j =>
    by_cases h : j = i
    · subst j; simp [LinearMap.funLeft, barVector]
    · have he : e j ≠ e i := fun hh => h (e.injective hh)
      simp [LinearMap.funLeft, barVector, h, he]
  | inr j => simp [LinearMap.funLeft, barVector]

omit [Fintype O] [Fintype P] in
theorem owner_reindex_column (e : P ≃ O) (i : P) :
    ownerReindex e (columnGenerator O (e i)) = columnGenerator P i := by
  rw [ownerReindex, columnGenerator, ExteriorAlgebra.map_apply_ι, columnGenerator]
  congr 1
  funext j
  cases j with
  | inl j => simp [LinearMap.funLeft, columnVector]
  | inr j =>
    by_cases h : j = i
    · subst j; simp [LinearMap.funLeft, columnVector]
    · have he : e j ≠ e i := fun hh => h (e.injective hh)
      simp [LinearMap.funLeft, columnVector, h, he]

theorem owner_reindex_quadratic_action (e : P ≃ O) (D : Matrix O O ℂ) :
    ownerReindex e (quadraticAction O D) = quadraticAction P (D.submatrix e e) := by
  simp only [quadraticAction, map_sum, map_smul, map_mul]
  rw [← e.sum_comp (fun i => ∑ j, D i j •
    (ownerReindex e (barGenerator O i) * ownerReindex e (columnGenerator O j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp (fun j => D (e i) j •
    (ownerReindex e (barGenerator O (e i)) * ownerReindex e (columnGenerator O j)))]
  simp only [owner_reindex_bar, owner_reindex_column, Matrix.submatrix_apply]

/-- Berezin evaluation of the actual action exponential, with an
explicit enumeration of the same independent generators. -/
theorem berezin_reindexed_exp_quadratic (e : Fin (Fintype.card O) ≃ O)
    (D : Matrix O O ℂ) :
    SectorPlane.orderedBerezinIntegral (Fintype.card O)
      (ownerReindex e (IsNilpotent.exp (quadraticAction O D))) =
      ChargedDirichlet.finiteBerezin D := by
  rw [IsNilpotent.map_exp (quadratic_action_nilpotent D) (ownerReindex e),
    owner_reindex_quadratic_action, ordered_berezin_exp_quadratic,
    Matrix.det_submatrix_equiv_self, ChargedDirichlet.finite_berezin_eq_det]

end Gaussian

section SourceConvention

variable {K r : Type*} [Fintype K] [DecidableEq K] [Fintype r] [DecidableEq r]

/-- The Euclidean source action has negative linear source terms.
Its negative exponential agrees with the established bordered-source
orientation. All finite signs are computed; no determinant inverse is used. -/
theorem euclidean_bordered_berezin
    (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (R : Matrix r (K × Fin 4) ℂ) (Q : Matrix (K × Fin 4) r ℂ) :
    ChargedDirichlet.finiteBerezin
        (-Matrix.fromBlocks (ownerGamma5 K * D) (-(ownerGamma5 K * Q))
          (-R) (0 : Matrix r r ℂ)) =
      ChargedDirichlet.finiteBerezin (Matrix.fromBlocks D Q (-R) 0) := by
  let B := Matrix.fromBlocks (ownerGamma5 K * D) (ownerGamma5 K * Q) (-R) (0 : Matrix r r ℂ)
  let T : Matrix ((K × Fin 4) ⊕ r) ((K × Fin 4) ⊕ r) ℂ :=
    Matrix.fromBlocks 1 0 0 (-(1 : Matrix r r ℂ))
  have hB : Matrix.fromBlocks (ownerGamma5 K * D) (-(ownerGamma5 K * Q)) (-R)
      (0 : Matrix r r ℂ) = B * T := by
    simp only [B, T, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_zero, add_zero, zero_add, neg_zero]
  have hT : T.det = (-1 : ℂ) ^ Fintype.card r := by
    simp only [T, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_neg,
      mul_one, one_mul]
  have hspin : (-1 : ℂ) ^ Fintype.card (K × Fin 4) = 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm _ 4, pow_mul]
    norm_num
  have hs : (-1 : ℂ) ^ Fintype.card ((K × Fin 4) ⊕ r) *
      (-1 : ℂ) ^ Fintype.card r = 1 := by
    rw [Fintype.card_sum, pow_add, hspin, one_mul, ← mul_pow]
    simp
  have he : ChargedDirichlet.finiteBerezin
      (-Matrix.fromBlocks (ownerGamma5 K * D) (-(ownerGamma5 K * Q))
        (-R) (0 : Matrix r r ℂ)) = ChargedDirichlet.finiteBerezin B := by
    rw [ChargedDirichlet.finite_berezin_eq_det, ChargedDirichlet.finite_berezin_eq_det,
      Matrix.det_neg, hB, Matrix.det_mul, hT]
    calc
      _ = ((-1 : ℂ) ^ Fintype.card ((K × Fin 4) ⊕ r) *
          (-1 : ℂ) ^ Fintype.card r) * B.det := by ring
      _ = B.det := by rw [hs, one_mul]
  rw [he]
  exact gamma5_bordered_berezin D R Q

/-- The same convention identity for the actual exterior exponential,
using the literal interleaved top-coefficient functional. -/
theorem euclidean_bordered_gaussian
    (D : Matrix (K × Fin 4) (K × Fin 4) ℂ)
    (R : Matrix r (K × Fin 4) ℂ) (Q : Matrix (K × Fin 4) r ℂ) :
    SectorPlane.orderedBerezinIntegral (Fintype.card ((K × Fin 4) ⊕ r))
      (ownerReindex (Fintype.equivFin ((K × Fin 4) ⊕ r)).symm
        (IsNilpotent.exp (-quadraticAction ((K × Fin 4) ⊕ r)
          (Matrix.fromBlocks (ownerGamma5 K * D) (-(ownerGamma5 K * Q)) (-R) 0)))) =
      ChargedDirichlet.finiteBerezin (Matrix.fromBlocks D Q (-R) 0) := by
  rw [← quadratic_action_neg, berezin_reindexed_exp_quadratic, euclidean_bordered_berezin]

end SourceConvention

end UV.DiracArrow

namespace UV.ExpandedFredholm

theorem maxwell_arrow_owner_card_sign {n : Type*} [Fintype n]
    (s : Finset MaxwellMomentum) :
    (-1 : ℂ) ^ Fintype.card (MaxwellArrowCarrier s n × Fin 4) = 1 := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm _ 4, pow_mul]
  norm_num

/-- The literal Euclidean Gaussian `exp(-S)` of the selected arrow
curvature has the physical parent Berezin value. The finite sign from
the exponential convention is one because every owner has four spins. -/
theorem maxwell_arrow_curvature_gaussian {n : Type*} [Fintype n] [DecidableEq n]
    (m L : ℝ) (x : MaxwellCoefficientSpace) (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ) :
    SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s n × Fin 4))
      (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s n × Fin 4)).symm
        (IsNilpotent.exp (-maxwellArrowCurvature m L x s e H J C))) =
      ChargedDirichlet.finiteBerezin (maxwellSpinScalarParent m L x s e H J C) := by
  rw [maxwell_arrow_curvature_eq_weighted_parent, ← DiracArrow.quadratic_action_neg,
    DiracArrow.berezin_reindexed_exp_quadratic]
  have he : ChargedDirichlet.finiteBerezin
      (-(DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
        maxwellArrowParentMatrix m L x s e H J C)) =
      ChargedDirichlet.finiteBerezin
        (DiracArrow.ownerGamma5 (MaxwellArrowCarrier s n) *
          maxwellArrowParentMatrix m L x s e H J C) := by
    simp only [ChargedDirichlet.finite_berezin_eq_det, Matrix.det_neg,
      maxwell_arrow_owner_card_sign, one_mul]
  rw [he, maxwell_arrow_weighted_berezin_eq_parent]

/-- One zero-source free denominator normalizes the actual curvature
Gaussian. The readout identity is the same physical normal-regulator
condition as in the parent theorem; no source equality is assumed. -/
theorem maxwell_arrow_relative_cutoff {n : Type*} [Fintype n] [DecidableEq n]
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L) (x : MaxwellCoefficientSpace)
    (s : Finset MaxwellMomentum) (e : ℝ)
    (H : Matrix n n ℂ) (J : Matrix n s ℂ) (C : Matrix s n ℂ)
    (hH : IsUnit (scalarSpinMatrix H).det)
    (hP : scalarSpinMatrix C * (scalarSpinMatrix H)⁻¹ * scalarSpinMatrix J =
      maxwellParentPoisson L s) :
    (SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s n × Fin 4))
      (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s n × Fin 4)).symm
        (IsNilpotent.exp (-maxwellArrowCurvature m L x s e H J C)))) /
      (SectorPlane.orderedBerezinIntegral (Fintype.card (MaxwellArrowCarrier s n × Fin 4))
        (DiracArrow.ownerReindex (Fintype.equivFin (MaxwellArrowCarrier s n × Fin 4)).symm
          (IsNilpotent.exp (-maxwellArrowCurvature m L x s 0 H J C)))) =
      maxwellDiracCutoffDet hm L x (maxwellFullSpinCutoff s) (e : ℂ) := by
  rw [maxwell_arrow_curvature_gaussian, maxwell_arrow_curvature_gaussian]
  simpa only [maxwellSpinScalarParent, Complex.ofReal_zero, mul_zero, zero_smul] using
    maxwell_normal_parent_relative hm hL x s (e : ℂ)
      (scalarSpinMatrix H) (scalarSpinMatrix J) (scalarSpinMatrix C) hH hP

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Arrow Gaussian audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.DiracArrow.exterior_bilinear_sum_exp,
    `UV.DiracArrow.quadratic_action_nilpotent,
    `UV.DiracArrow.ordered_gaussian_eq_exp_quadratic,
    `UV.DiracArrow.ordered_berezin_exp_quadratic,
    `UV.DiracArrow.owner_reindex_quadratic_action,
    `UV.DiracArrow.berezin_reindexed_exp_quadratic,
    `UV.DiracArrow.euclidean_bordered_gaussian,
    `UV.ExpandedFredholm.maxwell_arrow_owner_card_sign,
    `UV.ExpandedFredholm.maxwell_arrow_curvature_gaussian,
    `UV.ExpandedFredholm.maxwell_arrow_relative_cutoff]
  for name in roots do
    unless env.contains name do throwError "Missing arrow Gaussian root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.DiracArrow).isPrefixOf name || (`UV.ExpandedFredholm).isPrefixOf name ||
        (`UV.ChargedDirichlet).isPrefixOf name || (`UV.SectorPlane).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionDirac" ||
        name.toString.startsWith "_private.UV.ExpandedFredholm" then
      some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved arrow Gaussian axiom {dependency}"
  Lean.logInfo m!"Arrow Gaussian roots passed: {roots.size}"
  Lean.logInfo m!"Arrow Gaussian namespace audit passed: {names.length}"
  Lean.logInfo m!"Arrow Gaussian transitive axioms: {state.axioms.toList}"
