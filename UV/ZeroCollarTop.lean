import UV.ZeroCollarCostSum
import UV.ZeroCollarJensen

/-! Sum over cells to bound the full heat spectrum at each squared angular mass. This also proves the trace is finite at every positive time. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {n : ℕ} {t x : ℝ}

def density (x t r : ℝ) := if 0<r then exp (-t*wall x r) else 0

def roof (x t : ℝ) (n : ℕ) :=
  ∑ i : Fin n,density x t (edge n (i.val+1))*(free t/n)

def floorMass (x t : ℝ) (n : ℕ) :=
  ∑ i : Fin n,density x t (edge n i.val)*(free t/n)

theorem roof_estimate (ht : 0<t) (hn : 0<n) (x : ℝ) :
    (Summable fun p => exp (-t*right_cost x n p)) ∧
    (∑' p,exp (-t*right_cost x n p)) ≤ 2*n+roof x t n := by
  have hi : Summable (fun p => exp (-t*right_cost x n p)) := by
    apply (summable_prod_of_nonneg (fun _ => exp_nonneg _)).mpr
    exact ⟨fun i => (cheap_estimate ht hn (wall x (edge n (i.val+1)))).1,summable_of_finite_support (Set.toFinite _)⟩
  refine ⟨hi,?_⟩
  rw [hi.tsum_prod,tsum_fintype]
  calc
    _ ≤ ∑ i : Fin n,(2+density x t (edge n (i.val+1))*(free t/n)) := by
      apply Finset.sum_le_sum
      intro i _
      have hp : 0<edge n (i.val+1) := by
        unfold edge cut
        simp only [sub_zero,one_mul,zero_add]
        positivity
      rw [density,if_pos hp]
      exact (cheap_estimate ht hn (wall x (edge n (i.val+1)))).2
    _ = _ := by simp [Finset.sum_add_distrib,roof,mul_comm]

theorem trace_upper (B : Tower x) (hx : 0≤x) (ht : 0<t) (hn : 0<n) :
    Summable (B.kernel t) ∧ B.trace t≤2*n+roof x t n := by
  obtain ⟨hi,hu⟩ := roof_estimate ht hn x
  obtain ⟨hs,he⟩ := match_trace (fun i => (B.positive i).le) (counting B hx hn) ht.le hi
  exact ⟨hs,he.trans hu⟩

theorem Tower.summable (B : Tower x) (hx : 0≤x) (ht : 0<t) : Summable (B.kernel t) :=
  (trace_upper B hx ht Nat.zero_lt_one).1

end UV.QuarticTrace