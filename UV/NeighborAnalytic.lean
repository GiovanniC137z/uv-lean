import UV.NeighborPoles
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The positive-frequency response has a holomorphic rational series on the punctured plane. The same uniform estimate holds after deleting any set of terms. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.Neighbor
variable {μ b : ℝ}


def restrict (μ b : ℝ) (A : ℕ → Prop) [DecidablePred A] (n : ℕ) (w : ℂ) :=
  if A n then piece μ b n w else 0

theorem local_series (hm : 0<μ) (hb : 0<b) {A : ℕ → Prop} [DecidablePred A] {z : ℂ}
    (hz : ∀ n,A n → z+S μ b n≠0) :
    DifferentiableAt ℂ (fun w => ∑' n,restrict μ b A n w) z ∧
    ∃ d : ℝ,0<d ∧ ∃ g : ℕ → ℝ,Summable g ∧
      ∀ n,∀ w∈Metric.ball z d,‖restrict μ b A n w‖≤g n := by
  obtain ⟨d,hd,h⟩ := apart hm hb hz
  let R := ‖z‖+d
  let g := fun n => scale R d^2*cost μ b n
  have hg : Summable g := (summable hm hb).mul_left _
  have hl (n) (w) (hw : w∈Metric.ball z d) : ‖restrict μ b A n w‖ ≤ g n := by
    unfold restrict
    split_ifs with hi
    · refine bound hm hb hd n w ?_ (h n hi w hw)
      rw [Metric.mem_ball,dist_eq_norm] at hw
      have hle := norm_add_le (w-z) z
      rw [sub_add_cancel] at hle
      unfold R
      linarith
    · rw [norm_zero]
      obtain ⟨hs,hp,hq⟩ := pos_all hm hb n
      unfold g cost
      positivity
  refine ⟨?_,d,hd,g,hg,hl⟩
  refine DifferentiableOn.differentiableAt
    (Complex.differentiableOn_tsum_of_summable_norm hg ?_ Metric.isOpen_ball hl)
    (Metric.ball_mem_nhds z hd)
  intro n w hw
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun z => restrict μ b A n z) w
  by_cases hn : A n
  · have he : w+S μ b n≠0 := norm_ne_zero_iff.mp (hd.trans_le (h n hn w hw)).ne'
    simp only [restrict,if_pos hn,piece]
    fun_prop (disch := first | exact he | exact pow_ne_zero _ he)
  · simp only [restrict,if_neg hn]
    exact differentiableAt_const _

end UV.LateFinish.Neighbor
