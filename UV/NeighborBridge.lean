import UV.NeighborAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The rational continuation agrees with the complete subtracted angular series on its positive axis of definition. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.Neighbor
variable {μ b : ℝ}


def response (μ b C r : ℝ) (z : ℂ) := ((C*r:ℝ):ℂ) * ∑' n,piece μ b n z

theorem bridge (hm : 0<μ) (hb : 0<b) {x : ℝ} (hx : 0<x) (C r : ℝ) :
    response μ b C r x =
    ((3*C*r*b^2*(∑' n : ℕ, ((n:ℝ)+1)*(transverseI μ b 0 n-transverseI μ b x n))/x : ℝ):ℂ) := by
  have hi (n) :
      piece μ b n x =
        ((3*b^2*(((n:ℝ)+1)*(transverseI μ b 0 n-transverseI μ b x n))/x : ℝ):ℂ) := by
    rw [term hm hb hx n]
    simp only [piece,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_pow]
  unfold response
  simp_rw [hi]
  rw [←Complex.ofReal_tsum,tsum_div_const,tsum_mul_left,←Complex.ofReal_mul]
  congr 1
  ring

theorem regular (hm : 0<μ) (hb : 0<b) (C r : ℝ) {z : ℂ} (hz : ∀ n,z+S μ b n≠0) :
    DifferentiableAt ℂ (response μ b C r) z := by
  have hel := (local_series hm hb (A:=fun _ => True) (fun n _ => hz n)).1
  simpa only [response,restrict,if_true] using hel.const_mul ((C*r:ℝ):ℂ)

end UV.LateFinish.Neighbor
