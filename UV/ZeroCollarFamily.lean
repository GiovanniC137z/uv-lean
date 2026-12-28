import UV.ZeroCollarConvex
import UV.ZeroCollarTop
import UV.ZeroCollarNeutral
import UV.ZeroCollarSlope

/-! The heat coefficients are invariant under the choice of Green eigenbasis. A real shifted family is constructed including the neutral angular mode. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

abbrev Family := ∀ x : ℝ,0≤x → Tower x

def radialFamily : Family := fun _ hx => (tower_nonempty hx).some

def heat (S : Family) (t x : ℝ) := if h : 0≤x then (S x h).trace t else 0

def scaled (S : Family) (s x : ℝ) := s^3*heat S (s^8) x

variable (S : Family) {s t x y : ℝ}

theorem heat_eq (hx : 0≤x) (t : ℝ) : heat S t x=(S x hx).trace t := dif_pos hx

theorem heat_nn (t x : ℝ) : 0≤heat S t x := by
  unfold heat
  split
  · exact trace_nn _
  exact le_rfl

theorem fixed_heat (ht : 0<t) (hx : 0≤x) (B : Tower x) :
    heat S t x=B.trace t := by
  rw [heat_eq S hx]
  have hs := (S x hx).summable hx ht
  have hb := B.summable hx ht
  apply le_antisymm
  · simpa using trace_comparison hx le_rfl ht.le hb hs
  simpa using trace_comparison hx le_rfl ht.le hs hb

theorem heat_decay (ht : 0<t) (hx : 0≤x) (hy : x≤y) :
    heat S t y ≤ exp (-t*(y-x))*heat S t x := by
  rw [heat_eq S hx,heat_eq S (hx.trans hy)]
  exact trace_comparison hx hy ht.le ((S x hx).summable hx ht)
    ((S y (hx.trans hy)).summable (hx.trans hy) ht)

theorem heat_bend (ht : 0<t) : Bend (heat S t) := by
  intro x y a b hx hy ha hb hab
  have hz : 0≤a*x+b*y := by positivity
  rw [heat_eq S hx,heat_eq S hy,heat_eq S hz]
  exact trace_convex hx hy ht.le ha hb hab _ ((S x hx).summable hx ht)
    ((S y hy).summable hy ht) ((S _ hz).summable hz ht)

theorem scaled_decreases (hs : 0<s) (hx : 0≤x) (hy : x≤y) :
    scaled S s y≤scaled S s x := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤s^3)
  apply (heat_decay S (by positivity : 0<s^8) hx hy).trans
  exact mul_le_of_le_one_left (heat_nn S _ _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hs.le 8)) (sub_nonneg.mpr hy)))

theorem scaled_bend (hs : 0<s) : Bend (scaled S s) := by
  intro x y a b hx hy ha hb hab
  exact (mul_le_mul_of_nonneg_left
    (heat_bend S (by positivity : 0<s^8) hx hy ha hb hab)
    (pow_nonneg hs.le 3)).trans_eq (by unfold scaled;ring)

end UV.QuarticTrace