import UV.NextOpticalLandau

/-! The lowest neighboring-level coefficients and mass derivative. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.MagneticTail

def simple (b a h : ℝ) :=
  2*b^2*((a^3)⁻¹+(h^3)⁻¹)/(a+h)^2 + 4*b^2/(a^2*h^2*(a+h))
def double (b a h : ℝ) := 4*b^2*(a+h)/(a^2*h^2)
def threshold (b μ : ℝ) := (√(μ+b)+√(μ+3*b))^2

theorem level {a h X : ℝ} (ha : 0<a) (hh : 0<h) (hx : 0<X) (b : ℝ) :
    let S := (a+h)^2
    let A := 2*((a^3)⁻¹+(h^3)⁻¹)/3
    let B := 4*(a⁻¹+h⁻¹)*S/(3*a*h)
    let J := fun x => A/(x+S)+B/(x+S)^2
    3*b^2*(J 0-J X)/X = simple b a h/(X+S)+double b a h/(X+S)^2 := by
  intro S A B J
  have t := transverse_partial_fractions ha hh hx 1 1 b 0
  change 3*1*1*b^2*((0:ℕ)+1)*(J 0-J X)/X =
    3*1*1*b^2*((0:ℕ)+1)*(A/S+B/S^2)/(X+S)+
    (4*1*1*b^2*((0:ℕ)+1)*(a+h)/(a^2*h^2))/(X+S)^2 at t
  simp only [Nat.cast_zero,zero_add,mul_one] at t
  rw [t]
  unfold double
  congr 2
  unfold S A B simple
  field_simp
  ring

theorem slope {b μ : ℝ} (hb : 0<b) (hm : 0≤μ) :
    let a := √(μ+b)
    let h := √(μ+3*b)
    HasDerivAt (threshold b) ((a+h)^2/(a*h)) μ ∧
    double b a h/deriv (threshold b) μ = 4*b^2/(a*h*(a+h)) := by
  intro a h
  have ha : 0<a := by unfold a; positivity
  have hh : 0<h := by unfold h; positivity
  have ht : HasDerivAt (threshold b) ((a+h)^2/(a*h)) μ := by
    convert (((hasDerivAt_id' μ).add_const b).sqrt (by positivity) |>.add
      (((hasDerivAt_id' μ).add_const (3*b)).sqrt (by positivity))).pow 2 using 1
    change (a+h)^2/(a*h)=↑(2:ℕ)*(a+h)^(2-1)*(1/(2*a)+1/(2*h))
    norm_num
    field_simp
    ring
  refine ⟨ht,?_⟩
  rw [ht.deriv]
  unfold double
  field_simp

end UV.LateFinish.MagneticTail
