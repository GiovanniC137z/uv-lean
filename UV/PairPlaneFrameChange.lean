import UV.PairPlaneFrameTensor

/-! Orthogonal changes of polarization basis on a fixed plane preserve a two-sided contraction. The matrices represent the same response in the two coordinate systems. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

namespace Axes
variable {e : Direction} (U V : Axes e)

def transition : Mat := Matrix.of (fun i j => (V.component (U.pol i).val j : ℂ))

theorem perpendicular (i : Fin 3) : ⟪(U.pol i).val,e.val⟫ = 0 := by
  rw [real_inner_comm]
  exact U.kill i

theorem transpose_entry (i j : Fin 3) :
    U.transition V i j = V.transition U j i := by
  simp only [transition,Matrix.of_apply,component,real_inner_comm (U.pol i).val]

theorem coordinates (x : Q) (i : Fin 3) :
    ∑ j, (V.component x j : ℂ) * V.transition U j i = (U.component x i : ℂ) := by
  simp_rw [V.transpose_entry U]
  simp only [transition,Matrix.of_apply,←Complex.ofReal_mul,←Complex.ofReal_sum]
  rw [V.resolve,U.perpendicular,mul_zero,sub_zero]
  rfl

theorem transition_inv : U.transition V * V.transition U = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, (V.component (U.pol i).val k : ℂ) * V.transition U k j) = _
  rw [U.coordinates,U.pair,Matrix.one_apply]
  split <;> simp

def change : Mat →+* Mat where
  toFun A := U.transition V * A * V.transition U
  map_zero' := by simp
  map_one' := by rw [mul_one,transition_inv]
  map_add' A B := by rw [mul_add,add_mul]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [←mul_assoc (V.transition U) (U.transition V),V.transition_inv,one_mul]

theorem change_apply (A : Mat) :
    U.change V A = U.transition V * A * V.transition U := rfl

theorem lift_change (A : Mat) (x y : Q) :
    U.lift (U.change V A) x y = V.lift A x y := by
  have right (B : Mat) (i : Fin 3) :
      (∑ j, (B * V.transition U) i j * (U.component y j : ℂ)) =
        ∑ k, B i k * (V.component y k : ℂ) := by
    simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [←Finset.mul_sum]
    congr 1
    simp_rw [V.transpose_entry U,mul_comm _ (U.component y _ : ℂ)]
    exact V.coordinates U y k
  simp only [lift,change_apply,mul_assoc (_ : ℂ),←Finset.mul_sum]
  simp_rw [right]
  simp only [Finset.mul_sum,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [←mul_assoc,←Finset.sum_mul]
  rw [V.coordinates U]

end Axes

end UV.PairPlane.Diagonal.Screen
