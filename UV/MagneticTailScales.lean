import UV.MagneticTailCoefficients

/-! Uniform strong-field limits, expressed along arbitrary filters with
bounded nonnegative mass coordinate, including a moving mass. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.MagneticTail

def ratio (x y : ℝ) := 4/(x*y*(x+y))

theorem rescale {b μ : ℝ} (hb : 0<b) (hm : 0≤μ) :
    let a := √(μ+b)
    let h := √(μ+3*b)
    let x := √(μ/b+1)
    let y := √(μ/b+3)
    √b * simple b a h = simple 1 x y ∧
    double b a h/(√b * deriv (threshold b) μ) = ratio x y := by
  intro a h x y
  have ht : 0 < √b := by positivity
  have hx : 0<x := by unfold x; positivity
  have hy : 0<y := by unfold y; positivity
  have ha : a=√b*x := by
    unfold a x
    rw [←sqrt_mul hb.le]
    congr 1
    field_simp
  have hh : h=√b*y := by
    unfold h y
    rw [←sqrt_mul hb.le]
    congr 1
    field_simp
  have hr : (√b)^4=b^2 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_sqrt hb.le]
  constructor
  · unfold simple
    rw [ha,hh,←hr,←mul_add (√b) x y]
    field_simp
  · rw [mul_comm (√b),←div_div, (slope hb hm).2]
    change 4*b^2/(a*h*(a+h))/√b=_
    unfold ratio
    rw [ha,hh,←hr,←mul_add (√b) x y]
    field_simp

end UV.LateFinish.MagneticTail
