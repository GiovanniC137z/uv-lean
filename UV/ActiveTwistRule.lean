import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Ordered Leibniz rule on arbitrary noncommuting operator slots, for two independent source variations. -/
noncomputable section
open NormedSpace Filter
open scoped Topology
namespace UV.ActiveTwist
variable {A U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] {X Y D : U → A}


def v (i : U) (F : U → A) (x : U) := fderiv ℝ F x i

omit [CompleteSpace A] in
theorem v_mul {x : U} (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x) (i : U) :
    v i (X*Y) x = X x*v i Y x+v i X x*Y x := by
  unfold v
  rw [fderiv_mul' hx hy]
  rfl

omit [CompleteSpace A] in
theorem v_d {x : U} (hx : ContDiffAt ℝ 2 X x) (i : U) : DifferentiableAt ℝ (v i X) x :=
  ((hx.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const i)

omit [CompleteSpace A] in
theorem v2_mul {x : U} (hx : ContDiffAt ℝ 2 X x) (hy : ContDiffAt ℝ 2 Y x) (i j : U) :
    v j (v i (X*Y)) x =
      (X x*v j (v i Y) x+v j X x*v i Y x)+(v i X x*v j Y x+v j (v i X) x*Y x) := by
  have ha := hx.differentiableAt (by norm_num)
  have hb := hy.differentiableAt (by norm_num)
  have h : v i (X*Y) =ᶠ[𝓝 x] X*v i Y+v i X*Y := by
    filter_upwards [hx.eventually (by norm_num),hy.eventually (by norm_num)] with y hu hv
    exact v_mul (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)) i
  rw [←v_mul ha (v_d hy i),←v_mul (v_d hx i) hb]
  change fderiv ℝ (v i (X*Y)) x j=_
  rw [h.fderiv_eq,fderiv_add (ha.mul (v_d hy i)) ((v_d hx i).mul hb)]
  rfl

end UV.ActiveTwist
