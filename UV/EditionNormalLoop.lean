import UV.ExpandedHilbertSchmidtPreparation
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith

/-! The two normal insertions on one fixed Euclidean plane. The trace
is defined as a nonnegative extended sum so that a failed Hilbert–Schmidt
test cannot be hidden by the real tsum convention. -/
noncomputable section
namespace UV.NormalLoop
open UV.ExpandedHilbertSchmidt ContinuousLinearMap Filter
open scoped ENNReal ComplexInnerProductSpace Topology
open private UV.ExpandedHilbertSchmidt.basis_norm_squares from UV.ExpandedHilbertSchmidtPreparation

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

def cost (b : HilbertBasis ι ℂ H) (A : Op) :=
  ∑' i, ENNReal.ofReal (‖A (b i)‖^2)

omit [CompleteSpace H] in
theorem cost_finite (b : HilbertBasis ι ℂ H) (A : Op) :
    cost b A < ∞ ↔ Summable (fun i => ‖A (b i)‖^2) := by
  refine ⟨fun h => ?_,fun h => h.tsum_ofReal_lt_top⟩
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne

omit [CompleteSpace H] in
theorem cost_entries (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (A : Op) :
    cost b A = ∑' i, ∑' j, ENNReal.ofReal (‖⟪c j,A (b i)⟫‖^2) := by
  refine tsum_congr fun i => ?_
  have h := UV.ExpandedHilbertSchmidt.basis_norm_squares c (A (b i))
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable,h.tsum_eq]

theorem adjoint_cost (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (A : Op) :
    cost b A = cost c A.adjoint := by
  rw [cost_entries b c,cost_entries c b,ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  rw [adjoint_inner_right,norm_inner_symm]

/-- Contract the two insertions in the second covariance basis, leaving
the first covariance unexpanded. This also defines the divergent trace. -/
def two (b : HilbertBasis ι ℂ H) (C D T : Op) :=
  ∑' i, ENNReal.ofReal (⟪CFC.sqrt D (T (C (T (CFC.sqrt D (b i))))),b i⟫).re

theorem wick (b : HilbertBasis ι ℂ H) (C D T : Op)
    (hc : C.IsPositive) (hd : D.IsPositive) (ht : T.adjoint=T) :
    two b C D T = cost b ((CFC.sqrt C).comp (T.comp (CFC.sqrt D))) := by
  obtain ⟨hS,hc',_⟩ := positive_square_root C hc
  have hD := (positive_square_root D hd).1
  rw [hS] at hc'
  refine tsum_congr fun i => congrArg ENNReal.ofReal ?_
  let A := (CFC.sqrt C).comp (T.comp (CFC.sqrt D))
  have h := apply_norm_sq_eq_inner_adjoint_left A (b i)
  have hh : A.adjoint.comp A =
      (CFC.sqrt D).comp (T.comp (C.comp (T.comp (CFC.sqrt D)))) := by
    simp only [A,adjoint_comp,hD,hS,ht,comp_assoc]
    rw [←comp_assoc (CFC.sqrt C),hc']
  rw [hh] at h
  exact h.symm

theorem reverse (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (C D T : Op)
    (hc : C.IsPositive) (hd : D.IsPositive) (ht : T.adjoint=T) :
    two b C D T = two c D C T := by
  rw [wick b _ _ _ hc hd ht,wick c _ _ _ hd hc ht,adjoint_cost b c,adjoint_comp,
    adjoint_comp,(positive_square_root C hc).1,(positive_square_root D hd).1,ht,comp_assoc]

end UV.NormalLoop
