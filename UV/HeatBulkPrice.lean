import UV.HeatBulkSecond

/-! Any real coefficient in the quadratic exponential bound transfers to a sharp variance bound with exactly the same constant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def gauss (V:Cube n→ℝ) (u:Cube n) (c t:ℝ):=exp (t^2*c)*Z V u 0^2
def tangent (V:Cube n→ℝ) (u:Cube n) (c t:ℝ):=exp (t^2*c)*(2*t*c)*Z V u 0^2

theorem price (V:Cube n→ℝ) (u:Cube n) (c t:ℝ):
    gauss V u c t=(∫ x,exp (t^2*c/2)*tilt V u 0 x)^2:=by
  rw [gauss,integral_const_mul,mul_pow,←Real.exp_nat_mul,Z];norm_num;left;ring
theorem derivative (V:Cube n→ℝ) (u:Cube n) (c t:ℝ):
    HasDerivAt (gauss V u c) (tangent V u c t) t:=by
  have p:HasDerivAt (fun t:ℝ=>t^2*c) (2*t*c) t:=by
    simpa using ((hasDerivAt_id' t).pow 2).mul_const c
  exact p.exp.mul_const _
theorem second (V:Cube n→ℝ) (u:Cube n) (c:ℝ):
    HasDerivAt (tangent V u c) (2*(c*Z V u 0^2)) 0:=by
  have f:=(((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c).exp
  have g:=((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const c
  convert ((f.fun_mul g).mul_const (Z V u 0^2)) using 1
  simp;ring
theorem quadratic (V:Cube n→ℝ) (u:Cube n) (c:ℝ):
    Tendsto (fun t=>(gauss V u c t-Z V u 0^2)/t^2)
      (𝓝[≠] 0) (𝓝 (c*Z V u 0^2)):=by
  simpa only [show gauss V u c 0=Z V u 0^2 by simp [gauss]] using
    second_ratio (derivative V u c) (second V u c) (by simp [tangent])

end Source
end UV.HeatBulk
