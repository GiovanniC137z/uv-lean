import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Classification of a genuine O(4)-covariant rank-two coefficient tensor.
The orthogonal stabilizer, including reflections, removes every off-diagonal
entry and makes the three transverse diagonal entries equal.  The Ward
identity removes the remaining longitudinal entry.  No tensor ansatz or
symmetry of the bilinear form is assumed. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter

namespace UV

abbrev MomentumFour := EuclideanSpace ℝ (Fin 4)
abbrev EuclideanBilinearTensor := MomentumFour →ₗ[ℝ] MomentumFour →ₗ[ℝ] ℂ

def euclideanAxis (i : Fin 4) : MomentumFour := EuclideanSpace.basisFun (Fin 4) ℝ i

def OrthogonallyCovariantTensor (P : MomentumFour → EuclideanBilinearTensor) : Prop :=
  ∀ (U : MomentumFour ≃ₗᵢ[ℝ] MomentumFour) q x y,
    P (U q) (U x) (U y) = P q x y

theorem euclidean_axis_inner (i j : Fin 4) :
    inner ℝ (euclideanAxis i) (euclideanAxis j) = if i = j then 1 else 0 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j

theorem euclidean_axis_norm (i : Fin 4) : ‖euclideanAxis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).norm_eq_one i

theorem euclidean_axis_coordinate (i : Fin 4) (x : MomentumFour) :
    inner ℝ (euclideanAxis i) x = x i := EuclideanSpace.basisFun_inner (Fin 4) ℝ x i

theorem axis_reflection_fixed {i j : Fin 4} (hij : i ≠ j) :
    (ℝ ∙ euclideanAxis i)ᗮ.reflection (euclideanAxis j) = euclideanAxis j := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, euclidean_axis_inner, if_neg hij.symm]

theorem axis_reflection_negated (i : Fin 4) :
    (ℝ ∙ euclideanAxis i)ᗮ.reflection (euclideanAxis i) = -euclideanAxis i :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

theorem covariant_axis_off_diagonal
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (r : ℝ) {i j : Fin 4} (hij : i ≠ j) :
    P (r • euclideanAxis 0) (euclideanAxis i) (euclideanAxis j) = 0 := by
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := Ne.symm hij
    have h := hP (ℝ ∙ euclideanAxis j)ᗮ.reflection
      (r • euclideanAxis 0) (euclideanAxis 0) (euclideanAxis j)
    rw [map_smul, axis_reflection_fixed hj, axis_reflection_negated, map_neg] at h
    linear_combination -(1 / 2 : ℂ) * h
  · have h := hP (ℝ ∙ euclideanAxis i)ᗮ.reflection
      (r • euclideanAxis 0) (euclideanAxis i) (euclideanAxis j)
    rw [map_smul, axis_reflection_fixed hi, axis_reflection_negated,
      axis_reflection_fixed hij, map_neg, LinearMap.neg_apply] at h
    linear_combination -(1 / 2 : ℂ) * h

theorem transverse_axis_swap_fixes_zero {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    (ℝ ∙ (euclideanAxis i - euclideanAxis j))ᗮ.reflection (euclideanAxis 0) =
      euclideanAxis 0 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
    euclidean_axis_inner, euclidean_axis_inner, if_neg hi.symm, if_neg hj.symm, sub_self]

theorem covariant_axis_transverse_diagonal
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (r : ℝ) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    P (r • euclideanAxis 0) (euclideanAxis i) (euclideanAxis i) =
      P (r • euclideanAxis 0) (euclideanAxis j) (euclideanAxis j) := by
  have hswap : (ℝ ∙ (euclideanAxis i - euclideanAxis j))ᗮ.reflection
      (euclideanAxis i) = euclideanAxis j :=
    Submodule.reflection_sub (by rw [euclidean_axis_norm, euclidean_axis_norm])
  have h := hP (ℝ ∙ (euclideanAxis i - euclideanAxis j))ᗮ.reflection
    (r • euclideanAxis 0) (euclideanAxis i) (euclideanAxis i)
  rw [map_smul, transverse_axis_swap_fixes_zero hi hj, hswap] at h
  exact h.symm

theorem ward_axis_longitudinal_zero
    (P : MomentumFour → EuclideanBilinearTensor)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    {r : ℝ} (hr : r ≠ 0) (y : MomentumFour) :
    P (r • euclideanAxis 0) (euclideanAxis 0) y = 0 := by
  have he : euclideanAxis 0 ≠ 0 := by
    intro h
    have hnorm := euclidean_axis_norm 0
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have h := hWard (r • euclideanAxis 0) (smul_ne_zero hr he) y
  rw [map_smul, LinearMap.smul_apply, Complex.real_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hr)

theorem covariant_axis_tensor_entries
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    {r : ℝ} (hr : r ≠ 0) (i j : Fin 4) :
    P (r • euclideanAxis 0) (euclideanAxis i) (euclideanAxis j) =
      if i = j ∧ i ≠ 0 then P (r • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      simp only [ne_eq, not_true_eq_false, and_false, ite_false]
      exact ward_axis_longitudinal_zero P hWard hr _
    · rw [if_pos ⟨rfl, hi⟩]
      exact covariant_axis_transverse_diagonal P hP r hi (by decide)
  · rw [if_neg (fun h => hij h.1)]
    exact covariant_axis_off_diagonal P hP r hij

theorem euclidean_bilinear_coordinate_expansion (B : EuclideanBilinearTensor)
    (x y : MomentumFour) :
    B x y = ∑ i : Fin 4, ∑ j : Fin 4,
      ((x i * y j : ℝ) : ℂ) * B (euclideanAxis i) (euclideanAxis j) := by
  have hx : ∑ i : Fin 4, x i • euclideanAxis i = x :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x
  have hy : ∑ i : Fin 4, y i • euclideanAxis i = y :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y
  conv_lhs => rw [← hx, ← hy]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Complex.real_smul, Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem covariant_axis_tensor_classification
    (P : MomentumFour → EuclideanBilinearTensor) (hP : OrthogonallyCovariantTensor P)
    (hWard : ∀ q, q ≠ 0 → ∀ y, P q q y = 0)
    {r : ℝ} (hr : r ≠ 0) (x y : MomentumFour) :
    P (r • euclideanAxis 0) x y =
      ((inner ℝ x y - x 0 * y 0 : ℝ) : ℂ) *
        P (r • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) := by
  have he : P (r • euclideanAxis 0) x y =
      ∑ i : Fin 4, ∑ j : Fin 4, ((x i * y j : ℝ) : ℂ) *
        (if i = j ∧ i ≠ 0 then P (r • euclideanAxis 0) (euclideanAxis 1) (euclideanAxis 1) else 0) := by
    rw [euclidean_bilinear_coordinate_expansion]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [covariant_axis_tensor_entries P hP hWard hr]
  rw [he]
  have hi : inner ℝ x y = ∑ i : Fin 4, x i * y i := by
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_inner_mul_inner x y]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℝ x (euclideanAxis i) * inner ℝ (euclideanAxis i) y = _
    rw [real_inner_comm (euclideanAxis i) x, euclidean_axis_coordinate, euclidean_axis_coordinate]
  rw [hi]
  simp [Fin.sum_univ_four]
  ring

end UV
