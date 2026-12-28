import UV.PairDiracDominator
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual source derivatives, not formal placeholders. The identity
at every Hermitian background can be iterated in any order. All
labelled coefficients also make sense for complex source matrices. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]
    (D : Rule) {B : Mat J} (h : IsHermitian B) (V : ι → Mat J) (S : Finset ι)
    {a : ι} (ha : a∉S) (hv : IsHermitian (V a))

omit [Fintype J] [DecidableEq J] [Nonempty J] in
theorem real_vary {A B : Mat J} (h : IsHermitian B) (u : IsHermitian A) (y : ℝ) :
    IsHermitian (B+y • A) := by
  change star B=B at h
  change star A=A at u
  change star (B+y • A)=_
  rw [star_add,star_smul,h,u,star_trivial]

include h ha hv
theorem part_step (s : Bool) :
    HasDerivAt (fun t : ℝ => ∫ w,part D s (B+t • V a) V S w)
      (∫ w,part D s B V (insert a S) w) 0 := by
  let P := fun t : ℝ => B+t • V a
  have hc (t : ℝ) : IsHermitian (P t) := real_vary h hv t
  have hp (t : ℝ) : HasDerivAt P (V a) t := by
    simpa only [one_smul,P] using ((hasDerivAt_id' t).smul_const (V a)).const_add B
  obtain ⟨g,hg,he⟩ := part_dom D V (insert a S) (‖B‖+‖V a‖)
  have hb (t : ℝ) (ht : t∈Metric.ball (0:ℝ) 1) : ‖P t‖≤‖B‖+‖V a‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _)
      (by simpa [Metric.mem_ball] using le_of_lt (Metric.mem_ball.mp ht)))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun t => part D s (P t) V S) (F':=fun t => part D s (P t) V (insert a S))
    (μ:=volume) (x₀:=0) (bound:=g) zero_lt_one
    (Eventually.of_forall fun t => (part_cont D (hc t) V S s).aestronglyMeasurable)
    (part_int D (hc 0) V S s) (part_cont D (hc 0) V _ s).aestronglyMeasurable
    (ae_of_all _ fun w t ht => he (P t) (hc t) (hb t ht) s w) hg
    (ae_of_all _ fun w t _ => part_fresh D s V S ha (hp t) (hc t) w)).2
  simpa only [P,zero_smul,add_zero] using hd

theorem coefficient_step :
    HasDerivAt (fun t : ℝ => coefficient D (B+t • V a) V S)
      (coefficient D B V (insert a S)) 0 := by
  simp only [coefficient,Finset.insert_ne_empty,if_false,zero_add]
  exact (((part_step D h V S ha hv false).fun_sub
    (part_step D h V S ha hv true)).const_smul denomC⁻¹).const_add
    (if S=∅ then origin D • (1 : Mat J) else 0)

end UV.PairPlane.Diagonal
