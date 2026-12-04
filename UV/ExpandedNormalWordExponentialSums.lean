import UV.ExpandedNormalWordDyadic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Polynomial weights of arbitrary real degree remain summable against
strict exponential decay. These estimates provide the actual summable
within-component offset majorant in charged-component contraction.
-/

noncomputable section
open Real MeasureTheory
open scoped BigOperators

namespace UV.ExpandedNormalWord

theorem summable_shifted_rpow_mul_exp (a b : ℝ) (hb : 0 < b) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ a * exp (-b * (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt a
  have hs : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ N * exp (-b * (n : ℝ))) := by
    apply (((Real.summable_pow_mul_exp_neg_nat_mul N hb).comp_injective
      Nat.succ_injective).mul_right (exp b)).congr
    intro n
    have hcast : ((Nat.succ n : ℕ) : ℝ) = 1 + (n : ℝ) := by
      push_cast
      ring
    change ((Nat.succ n : ℕ) : ℝ) ^ N * exp (-b * (Nat.succ n : ℝ)) * exp b = _
    rw [hcast, mul_assoc, ← exp_add]
    congr 2
    ring
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
  intro n
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [← rpow_natCast]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact rpow_le_rpow_of_exponent_le (by linarith) hN.le

def offsetDecay (a b : ℝ) (t : ℤ) : ℝ :=
  (1 + |(t : ℝ)|) ^ a * exp (-b * |(t : ℝ)|)

theorem offsetDecay_pos (a b : ℝ) (t : ℤ) : 0 < offsetDecay a b t := by
  unfold offsetDecay
  positivity

theorem summable_offsetDecay (a b : ℝ) (hb : 0 < b) :
    Summable (offsetDecay a b) := by
  have hs := summable_shifted_rpow_mul_exp a b hb
  have habs (n : ℕ) : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
  apply Summable.of_nat_of_neg
  · simpa only [offsetDecay, Int.cast_natCast, habs] using hs
  · simpa only [offsetDecay, Int.cast_neg, Int.cast_natCast, abs_neg, habs] using hs

theorem summable_finite_integer_product {V : Type*} [Fintype V]
    (f : V → ℤ → ℝ) (hf0 : ∀ v t, 0 ≤ f v t) (hf : ∀ v, Summable (f v)) :
    Summable (fun t : V → ℤ => ∏ v, f v (t v)) := by
  classical
  have he : Measure.pi (fun _ : V => (Measure.count : Measure ℤ)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro t
    rw [← Set.univ_pi_singleton t, Measure.pi_pi, Set.univ_pi_singleton]
    simp
  have hi : ∀ v : V, Integrable (f v) Measure.count := by
    intro v
    apply integrable_count_iff.mpr
    simpa only [Real.norm_of_nonneg (hf0 v _)] using hf v
  have h := Integrable.fintype_prod hi
  rw [he, integrable_count_iff] at h
  simpa only [Real.norm_of_nonneg (Finset.prod_nonneg fun v _ => hf0 v _)] using h

theorem summable_offsetDecay_product {V : Type*} [Fintype V]
    (a : V → ℝ) (b : ℝ) (hb : 0 < b) :
    Summable (fun t : V → ℤ => ∏ v, offsetDecay (a v) b (t v)) :=
  summable_finite_integer_product _ (fun v t => (offsetDecay_pos (a v) b t).le)
    (fun v => summable_offsetDecay (a v) b hb)

end UV.ExpandedNormalWord
