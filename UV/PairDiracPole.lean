import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The formal photon inverse on the three transverse components.
No scalar reduction of a matrix response, no convergence of the
coupling series, and no choice of a direction at the origin enter
the argument. Each coefficient has a genuine limit along the chosen ray. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def regularRing : Subring (ℝ → ℂ) where
  carrier := {f | ContinuousAt f 0}
  add_mem' := fun hf hg => ContinuousAt.add hf hg
  mul_mem' := fun hf hg => ContinuousAt.mul hf hg
  zero_mem' := continuousAt_const
  one_mem' := continuousAt_const
  neg_mem' := fun hf => ContinuousAt.neg hf

abbrev RayValue := ↥regularRing
abbrev Transverse := Matrix (Fin 3) (Fin 3) RayValue
abbrev Formal := PowerSeries Transverse

def treeSeries (J : ℕ → Transverse) : Formal :=
  PowerSeries.mk fun n => if n=0 then 1 else J n

def inverseSeries (J : ℕ → Transverse) := PowerSeries.invOfUnit (treeSeries J) 1

theorem unit_tree (J : ℕ → Transverse) :
    PowerSeries.constantCoeff (treeSeries J)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,treeSeries,PowerSeries.coeff_mk,if_pos rfl]

theorem formal_inverse (J : ℕ → Transverse) :
    treeSeries J*inverseSeries J=1 ∧ inverseSeries J*treeSeries J=1 ∧
      PowerSeries.constantCoeff (inverseSeries J)=1 :=
  ⟨PowerSeries.mul_invOfUnit _ 1 (unit_tree J),PowerSeries.invOfUnit_mul _ 1 (unit_tree J),
    by simp [inverseSeries]⟩

def diagonalResidue (J : ℕ → Transverse) (n : ℕ) (i j : Fin 3) :=
  PowerSeries.coeff n (inverseSeries J) i j

def transversePole (J : ℕ → Transverse) (n : ℕ) (i j : Fin 3) (r : ℝ) :=
  (diagonalResidue J n i j).val r/((r:ℂ)^2)

theorem pole_limit (J : ℕ → Transverse) (n : ℕ) (i j : Fin 3) :
    Tendsto (fun r : ℝ => (r:ℂ)^2*transversePole J n i j r) (𝓝[>] 0)
      (𝓝 ((diagonalResidue J n i j).val 0)) := by
  have h : ContinuousAt (diagonalResidue J n i j).val 0 := (diagonalResidue J n i j).property
  apply (h.continuousWithinAt (s:=Ioi 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (mem_Ioi.mp hr))))).symm

theorem tree_residue (J : ℕ → Transverse) (i : Fin 3) :
    (diagonalResidue J 0 i i).val 0=1 := by
  rw [diagonalResidue,PowerSeries.coeff_zero_eq_constantCoeff_apply,(formal_inverse J).2.2,
    Matrix.one_apply_eq]
  rfl

end UV.PairPlane.Diagonal
