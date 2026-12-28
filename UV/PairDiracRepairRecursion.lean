import UV.PairDiracRepairCoefficient

/-! The same finite recurrence implements exponentiation of a connected source and formal division by a nonzero vacuum series. Every product still has the joint product measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

namespace Coeff

theorem flatten_good {u : List Coeff} (h : ∀ v ∈ u,Good v) : Good u.flatten := by
  intro t ht
  obtain ⟨v,hv,he⟩ := List.mem_flatten.mp ht
  exact h v hv t he

theorem flatten_sum (u : List Coeff) : sum u.flatten = (u.map sum).sum := by
  induction u with
  | nil => rfl
  | cons v u ih =>
    rw [List.flatten_cons,sum_append,ih,List.map_cons,List.sum_cons]

def solve (a : ℕ → Coeff) (b : ℕ → ℕ → Coeff) (n : ℕ) : Coeff :=
  a n ++ (List.ofFn (fun i : Fin n => times (b n i.val) (solve a b i.val))).flatten
termination_by n
decreasing_by exact i.isLt

theorem solve_good {a : ℕ → Coeff} {b : ℕ → ℕ → Coeff} (ha : ∀ n,Good (a n))
    (hb : ∀ n i, i<n → Good (b n i)) (n : ℕ) : Good (solve a b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [solve]
    refine append (ha n) (flatten_good (fun v hv => ?_))
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact good_times (hb _ _ i.isLt) (ih _ i.isLt)

theorem solve_value (a : ℕ → Coeff) (b : ℕ → ℕ → Coeff) (n : ℕ) :
    sum (solve a b n) = sum (a n)+∑ i : Fin n,sum (b n i.val)*sum (solve a b i.val) := by
  rw [solve a b n,sum_append,flatten_sum,List.map_ofFn,Fin.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => sum_times _ _

def quotient (c : ℂ) (A D : ℕ → Coeff) :=
  solve (fun n => scale c⁻¹ (A n)) (fun n i => scale (-c⁻¹) (D (n-i)))

theorem quotient_good (c : ℂ) {A D : ℕ → Coeff} (ha : ∀ n,Good (A n))
    (hd : ∀ n,Good (D n)) (n : ℕ) : Good (quotient c A D n) :=
  solve_good (fun r => good_scale _ (ha r)) (fun _ _ _ => good_scale _ (hd _)) n

theorem quotient_value {c : ℂ} (hc : c≠0) (A D : ℕ → Coeff) (n : ℕ) :
    c*sum (quotient c A D n) + (∑ i : Fin n,sum (D (n-i.val))*sum (quotient c A D i.val)) =
      sum (A n) := by
  conv_lhs =>
    lhs
    rhs
    unfold quotient
    rw [solve_value]
  simp only [sum_scale,neg_mul,mul_assoc,Finset.sum_neg_distrib,←Finset.mul_sum]
  unfold quotient
  rw [←sub_eq_add_neg,←mul_sub,mul_inv_cancel_left₀ hc,sub_add_cancel]

end Coeff

end UV.FixedShell
