import UV.PairPlaneFrameQuaternion

/-! The transverse projector is the sum over any orthonormal completion of the given unit direction. At omitted momentum zero only the projector is zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

structure Axes (e : Direction) where
  frame : OrthonormalBasis (Fin 4) ℝ Q
  first : frame 0 = e.val

def canonical (e : Direction) : Axes e := ⟨basis e,axis e⟩

namespace Axes
variable {e : Direction} (U : Axes e)

def pol (j : Fin 3) : Direction := ⟨U.frame j.succ,U.frame.orthonormal.norm_eq_one _⟩

def component (x : Q) (i : Fin 3) := ⟪x,(U.pol i).val⟫

theorem pair (i j : Fin 3) :
    U.component (U.pol i).val j = if i=j then 1 else 0 := by
  change ⟪U.frame i.succ,U.frame j.succ⟫ = _
  rw [orthonormal_iff_ite.mp U.frame.orthonormal]
  simp

theorem kill (j : Fin 3) : U.component e.val j = 0 := by
  change ⟪e.val,U.frame j.succ⟫ = 0
  rw [←U.first]
  exact U.frame.orthonormal.inner_eq_zero (Fin.succ_ne_zero j).symm

theorem resolve (x y : Q) :
    (∑ j, U.component x j * U.component y j) =
      ⟪x,y⟫ - ⟪x,e.val⟫*⟪y,e.val⟫ := by
  have r := U.frame.sum_inner_mul_inner x y
  rw [Fin.sum_univ_succ,U.first] at r
  simp_rw [real_inner_comm y] at r
  rw [real_inner_comm x y] at r
  rw [←r]
  change _ = _ + (∑ j, U.component x j * U.component y j) - _
  ring

theorem component_bound (x : Q) (i : Fin 3) : |U.component x i| ≤ ‖x‖ :=
  (abs_real_inner_le_norm _ _).trans_eq (by rw [(U.pol i).property,mul_one])

end Axes

theorem projector (k : Q) (U : Axes (normal k)) (x y : Direction) :
    projectionT x y k =
      if k=0 then 0 else ∑ j, U.component x.val j * U.component y.val j := by
  rw [projectionT,U.resolve]

theorem projector_ray (e : Direction) (U : Axes e) {r : ℝ} (p : 0 < r)
    (x y : Direction) :
    projectionT x y (r • e.val) = ∑ j, U.component x.val j * U.component y.val j := by
  have a : ‖r • e.val‖ = r := by rw [norm_smul,e.property,mul_one,Real.norm_of_nonneg p.le]
  have z := norm_ne_zero_iff.mp (a.trans_ne p.ne')
  rw [projectionT,if_neg z,U.resolve]
  have n : (normal (r • e.val)).val = e.val := by
    simp only [normal,if_neg z,a,inv_smul_smul₀ p.ne']
  rw [n]

end UV.PairPlane.Diagonal.Screen
