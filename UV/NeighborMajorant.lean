import UV.MagneticTailCoefficients
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Positive majorant for the two partial fractions. It is summable by evaluating the subtracted heat series at squared frequency one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.Neighbor
variable {μ b : ℝ}


def a (μ b : ℝ) (n : ℕ) := Real.sqrt (level μ b n)
def S (μ b : ℝ) (n : ℕ) := (a μ b n+a μ b (n+1))^2
def P (μ b : ℝ) (n : ℕ) := ((n:ℝ)+1)*MagneticTail.simple b (a μ b n) (a μ b (n+1))
def Q (μ b : ℝ) (n : ℕ) := ((n:ℝ)+1)*MagneticTail.double b (a μ b n) (a μ b (n+1))
def cost (μ b : ℝ) (n : ℕ) := P μ b n/(1+S μ b n)+Q μ b n/(1+S μ b n)^2

theorem pos (hm : 0<μ) (hb : 0<b) (n : ℕ) : 0<a μ b n := by unfold a level; positivity
theorem pos_all (hm : 0<μ) (hb : 0<b) (n : ℕ) :
    0<S μ b n ∧ 0<P μ b n ∧ 0<Q μ b n := by
  have := pos hm hb n
  have := pos hm hb (n+1)
  unfold S P Q MagneticTail.simple MagneticTail.double
  exact ⟨by positivity,by positivity,by positivity⟩

theorem term (hm : 0<μ) (hb : 0<b) {x : ℝ} (hx : 0<x) (n : ℕ) :
    3*b^2*(((n:ℝ)+1)*(transverseI μ b 0 n - transverseI μ b x n))/x =
      P μ b n/(x+S μ b n)+Q μ b n/(x+S μ b n)^2 := by
  have he := MagneticTail.level (pos hm hb n) (pos hm hb (n+1)) hx b
  let u := a μ b n
  let v := a μ b (n+1)
  let A := 2*((u^3)⁻¹+(v^3)⁻¹)/3
  let B := 4*(u⁻¹+v⁻¹)*(u+v)^2/(3*u*v)
  let J := fun y => A/(y+S μ b n)+B/(y+S μ b n)^2
  have hi (y : ℝ) (hy : 0≤y) : transverseI μ b y n=J y := by
    rw [transverse_closed hm hb hy]
    unfold J A B S u v a
    simp only [div_div]
  rw [hi 0 le_rfl,hi x hx.le]
  change 3*b^2*(J 0-J x)/x = MagneticTail.simple b u v/(x+S μ b n)+
    MagneticTail.double b u v/(x+S μ b n)^2 at he
  unfold P Q
  rw [show 3*b^2*(((n:ℝ)+1)*(J 0-J x))/x = ((n:ℝ)+1)*(3*b^2*(J 0-J x)/x) by ring,he]
  unfold u v
  ring

theorem summable (hm : 0<μ) (hb : 0<b) : Summable (cost μ b) := by
  refine (((transverse_series hm hb le_rfl).sub (transverse_series hm hb zero_le_one)).mul_left
    (3*b^2)).congr (fun n => ?_)
  simpa only [Pi.sub_apply,div_one,mul_sub] using term hm hb zero_lt_one n

end UV.LateFinish.Neighbor
