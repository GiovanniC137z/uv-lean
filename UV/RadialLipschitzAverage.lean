import UV.OpticalEndpointFormWeight
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.BoundedVariation

/-! Average a smooth uniform approximant over one interval of length h. An error h² before averaging costs at most 2h in the resulting derivative. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

def primitive (g:ℝ→ℝ) (x:ℝ):=∫ t in (0:ℝ)..x,g t
def average (g:ℝ→ℝ) (h x:ℝ):=(primitive g (x+h) - primitive g x)/h
def slope (g:ℝ→ℝ) (h x:ℝ):=(g (x+h)-g x)/h

variable {g f:ℝ→ℝ} {K:ℝ≥0} {h:ℝ}

theorem primitive_diff (c:Continuous g) (x:ℝ):HasDerivAt (primitive g) (g x) x:=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem primitive_smooth (c:ContDiff ℝ ∞ g):ContDiff ℝ ∞ (primitive g):=by
  rw [contDiff_infty_iff_deriv,show deriv (primitive g)=g from
    funext fun x=>(primitive_diff c.continuous x).deriv]
  exact ⟨fun x=>(primitive_diff c.continuous x).differentiableAt,c⟩

theorem average_smooth (c:ContDiff ℝ ∞ g) (h:ℝ):ContDiff ℝ ∞ (average g h):=by
  have a:=primitive_smooth c
  exact ((a.comp (contDiff_id.add contDiff_const)).sub a).div_const _

theorem average_deriv (c:Continuous g) (h x:ℝ):deriv (average g h) x=slope g h x:=by
  have a:=((primitive_diff c (x+h)).comp x ((hasDerivAt_id' x).add_const h))
  rw [mul_one] at a
  exact ((a.sub (primitive_diff c x)).div_const h).deriv

theorem slope_close (a:0<h) (b:∀ x,dist (g x) (f x)<h^2) (x:ℝ):
    |slope g h x - slope f h x|≤2*h:=by
  rw [slope,slope,←sub_div,abs_div,abs_of_pos a,div_le_iff₀ a]
  have q:=b (x+h)
  have r:=b x
  rw [Real.dist_eq] at q r
  rw [show g (x+h)-g x-(f (x+h)-f x)=(g (x+h)-f (x+h))-(g x-f x) by ring]
  exact (abs_sub ..).trans (by linarith)

theorem average_close (c:Continuous g) (l:LipschitzWith K f)
    (a:0<h) (b:∀ x,dist (g x) (f x)<h^2) (x:ℝ):
    |average g h x-f x|≤h^2+K*h:=by
  have v:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (c.intervalIntegrable (0:ℝ) x) (c.intervalIntegrable x (x+h))
  have r:average g h x-f x=(∫ t in x..x+h,g t-f x)/h:=by
    rw [average,primitive,primitive,←v,intervalIntegral.integral_sub (c.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul]
    field_simp
    ring
  rw [r,abs_div,abs_of_pos a,div_le_iff₀ a,←Real.norm_eq_abs]
  have y:x≤x+h:=by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h^2+K*h) ?_).trans ?_
  · intro t ht
    rw [uIoc_of_le y] at ht
    rw [←dist_eq_norm]
    refine (dist_triangle _ (f t) _).trans (add_le_add (b _).le ((l.dist_le_mul _ _).trans ?_))
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) K.coe_nonneg
  · rw [add_sub_cancel_left,abs_of_pos a]


end UV.WilsonForm.Decay.Localization
