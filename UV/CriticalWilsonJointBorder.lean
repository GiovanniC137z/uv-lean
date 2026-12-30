import UV.CriticalWilsonJointPerturb
import UV.ZeroProbeBorder

/-! The free compression acts in the charged block only. Padding it by the finite probe slots leaves its regularized determinant unchanged. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson.Simultaneous

set_option maxHeartbeats 1500000

open UV.WilsonCharge UV.CellSpectrum Matrix
open scoped Matrix.Norms.Frobenius
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
variable (s : Finset I) (a : HSKernel I) (u v : J → ℓ²(I,ℂ))

open private det_reindex from UV.WilsonChargeProbeCut

def block (J : Type) [Fintype J] [DecidableEq J] :=
  hsSection (borderSet J s) (padKernel I J a)

def edge := hsSection (borderSet J s) (probeBorder u v)

theorem block_det : regularizedDet (block s a J) = regularizedDet (hsSection s a) := by
  rw [det_reindex _ (borderEquiv J s)]
  have hp : (block s a J).submatrix (borderEquiv J s) (borderEquiv J s) =
      fromBlocks (hsSection s a) 0 0 0 := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [hp,regularizedDet,regularizedDet]
  have htr : (fromBlocks (hsSection s a) 0 0 (0 : Matrix J J ℂ)).trace =
      (hsSection s a).trace := by
    simp [trace,Matrix.diag,Fintype.sum_sum_type]
  rw [htr,←fromBlocks_one,fromBlocks_add]
  simp

omit [DecidableEq I] in
theorem block_skew (h : (hsSection s a)ᴴ = -hsSection s a) :
    (block s a J)ᴴ = -block s a J := by
  ext i j
  obtain ⟨i,rfl⟩ := (borderEquiv J s).surjective i
  obtain ⟨j,rfl⟩ := (borderEquiv J s).surjective j
  cases i <;> cases j
  · exact congrFun (congrFun h _) _
  all_goals
    change star (0:ℂ) = -(0:ℂ)
    simp

omit [DecidableEq I] in
theorem block_support {i j : borderSet J s} (h : block s a J i j ≠ 0) :
    i.val.isLeft ∧ j.val.isLeft := by
  rcases i with ⟨i|i,hi⟩ <;> rcases j with ⟨j|j,hj⟩
  · exact ⟨rfl,rfl⟩
  all_goals exact (h rfl).elim

omit [DecidableEq I] in
theorem edge_support {i j : borderSet J s} (h : i.val.isLeft) (g : j.val.isLeft) :
    edge s u v i j = 0 := by
  rcases i with ⟨i|i,hi⟩ <;> rcases j with ⟨j|j,hj⟩
  · rfl
  all_goals simp at h g

omit [DecidableEq I] in
theorem no_trace : (block s a J * edge s u v).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : block s a J i j = 0
  · rw [h,zero_mul]
  obtain ⟨p,q⟩ := block_support s a h
  rw [edge_support s u v q p,mul_zero]

omit [DecidableEq I] in
theorem sandwich : block s a J * edge s u v * block s a J = 0 := by
  ext i j
  rw [Matrix.zero_apply,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : block s a J k j = 0
  · rw [h,mul_zero]
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases g : block s a J i m = 0
  · rw [g,zero_mul]
  rw [edge_support s u v (block_support s a g).2 (block_support s a h).1,mul_zero]

end UV.CriticalWilson.Simultaneous
