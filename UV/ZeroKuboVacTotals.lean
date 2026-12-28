import UV.ZeroKuboVacWeighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Squared bounds for a finite collection of channels or legs. The only combinatorial losses in this estimate are polynomial. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {F : I → X → ℝ} {B : ℝ}

theorem sum_square (f : I → ℝ) :
    (∑ i,f i)^2 ≤ (Fintype.card I:ℝ) * ∑ i,f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1:ℝ)) f

theorem budget_total (hm : ∀ i,Measurable (F i)) (hb : ∀ i,Budget μ (F i) B) :
    Budget μ (fun x => ∑ i,F i x) ((Fintype.card I:ℝ)^2 * B) := by
  let n : ℝ := Fintype.card I
  have hn : 0≤n := by unfold n;positivity
  have hi : Integrable (fun x => ∑ i,F i x^2) μ :=
    integrable_finset_sum _ fun i _ => (hb i).1
  have he (x) : ‖(∑ i,F i x)^2‖ ≤ n * ∑ i,F i x^2 :=
    (Real.norm_of_nonneg (sq_nonneg _)).le.trans (sum_square (fun i => F i x))
  have hs := (hi.const_mul n).mono'
    ((Finset.measurable_sum _ fun i _ => hm i).pow_const 2).aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hs,(integral_mono hs (hi.const_mul _) (fun x => (le_abs_self _).trans (he x))).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => (hb i).1),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  exact (Finset.sum_le_sum (fun i _ => (hb i).2)).trans_eq (by simp)

theorem Budget.sub {f g : X → ℝ} {a b : ℝ} (h : Budget μ f a) (k : Budget μ g b)
    (hf : Measurable f) (hg : Measurable g) :
    Budget μ (fun x => f x-g x) (2*(a+b)) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,neg_one_sq,one_mul] using
    h.add (k.scale (-1)) hf (measurable_const.mul hg)

end UV.SlabPhoton.Vacuum
