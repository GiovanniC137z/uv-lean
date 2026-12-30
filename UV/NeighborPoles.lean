import UV.NeighborBound
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Distinct neighboring transitions escape to infinity. Any point after deleting its resonant level has a neighborhood with a positive distance from every remaining resonance. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.Neighbor
variable {μ b : ℝ}


theorem higher (hm : 0<μ) (hb : 0<b) : StrictMono (S μ b) := by
  have h : StrictMono (a μ b) := by
    intro n m hnm
    have hl : (n:ℝ)<m := by exact_mod_cast hnm
    unfold a level
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  intro n m hnm
  exact pow_lt_pow_left₀ (add_lt_add (h hnm) (h (Nat.succ_lt_succ hnm)))
    (add_nonneg (pos hm hb n).le (pos hm hb _).le) (by decide)

theorem escape (hm : 0<μ) (hb : 0<b) : Tendsto (S μ b) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_)
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hb)
  have hs : b*n ≤ (a μ b n)^2 := by
    unfold a level
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := pos hm hb n
  have hh := pos hm hb (n+1)
  unfold S
  exact hs.trans (by nlinarith)

theorem apart (hm : 0<μ) (hb : 0<b) {z : ℂ} {A : ℕ → Prop}
    (hz : ∀ n,A n → z+S μ b n≠0) :
    ∃ d : ℝ,0<d ∧ ∀ n,A n → ∀ w∈Metric.ball z d,d ≤ ‖w+S μ b n‖ := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((escape hm hb).eventually (eventually_ge_atTop (1+‖z‖)))
  let g := fun n => if A n then ‖z+S μ b n‖ else (1:ℝ)
  let I := Finset.range (N+1)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image I g ⟨0,Finset.mem_range.mpr (by omega)⟩
  let e := min (g i) 1
  have hp : 0<e := by
    have h : 0<g i := by
      unfold g
      split_ifs with hi
      · exact norm_pos_iff.mpr (hz i hi)
      · norm_num
    exact lt_min h zero_lt_one
  refine ⟨e/2,half_pos hp,?_⟩
  intro n hn w hw
  have hle : e ≤ ‖z+S μ b n‖ := by
    by_cases h : n≤N
    · exact (min_le_left _ _).trans ((hi n (Finset.mem_range.mpr (by omega))).trans_eq
        (if_pos hn))
    · have ha := hN n (by omega)
      have hh := norm_sub_le (z+(S μ b n:ℂ)) z
      rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (pos_all hm hb n).1.le] at hh
      exact (min_le_right _ _).trans (by linarith)
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have hl := norm_sub_le (w+(S μ b n:ℂ)) (w-z)
  rw [show w+(S μ b n:ℂ)-(w-z) = z+(S μ b n:ℂ) by ring] at hl
  linarith

end UV.LateFinish.Neighbor
