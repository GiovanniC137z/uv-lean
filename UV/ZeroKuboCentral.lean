import UV.ZeroKuboIdentity

/-! Radial formula with a separate unitary gauge chosen at each rooted diagonal entry. A bound uniform in the radial parameter controls the complete log determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

def gap (A B C : Mat I) (t : ℝ) : Mat I :=
  (response B t-response A t)+(response C t-response A t)

theorem gap_expand {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C) (t : ℝ) :
    gap A B C t = inverseAt A t*(((B-A)+(C-A))-
      ((t:ℂ) • double (B-A) (inverseAt B t)+(t:ℂ) • double (C-A) (inverseAt C t)))*inverseAt A t := by
  rw [gap,response_expand h k,response_expand h l,←add_mul,←mul_add]
  congr 2
  abel

def difference (A B C : Mat I) (t : ℝ) :=
   (radial B t-radial A t)+(radial C t-radial A t)

theorem diff_deriv {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C) (t : ℝ) :
    HasDerivAt (difference A B C) (gap A B C t).trace.re t := by
  simpa only [gap,response,trace_add,trace_sub,Complex.add_re,Complex.sub_re] using
    ((radial_deriv k t).sub (radial_deriv h t)).fun_add ((radial_deriv l t).sub (radial_deriv h t))

theorem gap_twist {A B C : Mat I} (k : Skew B) (l : Skew C)
    (p q : I → ℂ) (hp : ∀ i,conj (p i)= -p i) (hq : ∀ i,conj (q i)= -q i) (t : ℝ) (i : I) :
    gap A (twist p B) (twist q C) t i i=gap A B C t i i := by
  simp only [gap,response,Matrix.add_apply,Matrix.sub_apply,
    root_invariant p k hp,root_invariant q l hq]

theorem reduce_central {A B C : Mat I} (h : Skew A) (k : Skew B) (l : Skew C)
    {f : I → ℝ} (he : ∀ (t : ℝ), t∈Icc (0:ℝ) 1 → ∀ i, ‖gap A B C t i i‖ ≤ f i) :
    |radial B 1+radial C 1-2*radial A 1| ≤ ∑ i,f i := by
  have hh : ‖difference A B C 1 - difference A B C 0‖ ≤ ∑ i,f i := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f':=fun t => (gap A B C t).trace.re)
      (fun t _ => (diff_deriv h k l t).hasDerivWithinAt)
    intro t ht
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum
      fun i _ => he t (Ico_subset_Icc_self ht) i))
  rw [Real.norm_eq_abs,difference,difference,show radial A 0=0 by simp [radial,compressedPencil],
    show radial B 0=0 by simp [radial,compressedPencil],show radial C 0=0 by simp [radial,compressedPencil]] at hh
  convert hh using 2
  ring

end UV.SlabPhoton.FiniteHop
