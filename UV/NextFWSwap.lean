import UV.NextFWDyson
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Mixed physical endpoint relabeling need not preserve unitarity. -/
noncomputable section
namespace UV.SectorPlane.Boundary
open Matrix
open scoped Matrix
abbrev Slots (d:ℕ) := Fin d × Fin d
abbrev Block (d:ℕ) := Matrix (Slots d) (Slots d) ℂ

def swap (d:ℕ) : Block d := Matrix.of fun i j => if i.swap=j then 1 else 0
def transposeA {d:ℕ} (B:Block d) : Block d :=
  Matrix.of fun i j => B (i.1,j.2) (j.1,i.2)
def omega (d:ℕ) (i:Slots d) : ℂ := if i.1=i.2 then 1 else 0

theorem swap_unitary (d:ℕ) :
    (swap d)ᴴ * swap d=1 ∧ swap d * (swap d)ᴴ=1 := by
  have h : (swap d)ᴴ=swap d := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [swap,Prod.mk.injEq,and_comm,eq_comm]
  have e : swap d * swap d=1 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single i.swap]
    · simp [swap,Matrix.one_apply]
    · intro x _ hx
      simp [swap,Ne.symm hx]
    · simp
  rw [h]
  exact ⟨e,e⟩

theorem swap_partial_transpose (d:ℕ) :
    transposeA (swap d)=vecMulVec (omega d) (star (omega d)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [transposeA,swap,omega,Prod.mk.injEq,vecMulVec,eq_comm]
  split <;> simp_all

theorem swap_partial_not_unitary {d:ℕ} (h:1<d) :
    (transposeA (swap d))ᴴ*transposeA (swap d) ≠ 1 := by
  intro e
  have b := Matrix.rank_mul_le_right (transposeA (swap d))ᴴ (transposeA (swap d))
  rw [e,Matrix.rank_one,swap_partial_transpose] at b
  have le := b.trans (rank_vecMulVec_le _ _)
  simp [Slots] at le
  nlinarith

theorem swap_partial_rank {d:ℕ} (h:0<d) :
    (transposeA (swap d)).rank = 1 := by
  rw [swap_partial_transpose]
  refine le_antisymm (rank_vecMulVec_le _ _) ?_
  let a : Slots d := (⟨0,h⟩,⟨0,h⟩)
  let V : Matrix (Slots d) (Fin 1) ℂ := Matrix.of fun i _=> if a=i then 1 else 0
  let B := vecMulVec (omega d) (star (omega d))
  have eq : Vᴴ*B*V=1 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single a]
    · rw [Matrix.mul_apply,Finset.sum_eq_single a]
      · simp [V,B,Matrix.one_apply,Subsingleton.elim i j,a,omega,vecMulVec]
      · intro k _ ne
        simp [V,Ne.symm ne]
      · simp
    · intro k _ ne
      simp [V,Ne.symm ne]
    · simp
  have le := (Matrix.rank_mul_le_left (Vᴴ*B) V).trans (Matrix.rank_mul_le_right Vᴴ B)
  rw [eq,Matrix.rank_one] at le
  exact le

end UV.SectorPlane.Boundary
