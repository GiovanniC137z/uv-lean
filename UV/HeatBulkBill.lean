import UV.HeatBulkMarked

/-! Estimate the normalized variation before taking the source to zero. The Gaussian mass cancels when comparing the two tilts. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

variable (h:Curvature V δ) (hv:BoundedLog V) (u:Cube n) (c t:ℝ)
include h hv
theorem mass_error (b:ceiling δ (quad u) c*t^2≤1):
    |2*(changedMass V u c t-Z V u 0)-(bill V u t+(c*t^2)*Z V u 0)|≤
    2*(ceiling δ (quad u) c*t^2)^2*Z V u 0:=by
  let g:=tilt V u 0
  let f:=tilt (changed V u c t) u 0
  have i:Integrable g:=light_int (tilt_light hv u 0)
  have j:Integrable f:=light_int (tilt_light (changed_bound hv u c t) u 0)
  have k:=bill_int h hv u t
  have p (x:Cube n):0<g x:=exp_pos _
  have e (x:Cube n):f x=exp (mark V u c t x)*g x:=by
    unfold f g tilt
    rw [←Real.exp_add,exponent,changed,exponent]
    congr 1;ring
  rw [changedMass,bill,Z,Z,←integral_sub j i,←integral_const_mul,
    ←integral_const_mul,←integral_add k (i.const_mul _),←integral_sub ((j.sub' i).const_mul _)
      (k.add'' (i.const_mul _)),←integral_const_mul,←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i.const_mul _) (ae_of_all _ fun x=>?_)
  change ‖2*(f x-g x)-(diff V x (t • u)*g x+(c*t^2)*g x)‖≤_*g x
  rw [e,show 2*(exp (mark V u c t x)*g x-g x)-(diff V x (t • u)*g x+c*t^2*g x)=
      (2*(exp (mark V u c t x)-1)-(diff V x (t • u)+c*t^2))*g x by ring,
      Real.norm_eq_abs,abs_mul,abs_of_pos (p x)]
  exact mul_le_mul_of_nonneg_right (mark_close h u c t b x) (p x).le

theorem bill_bound (z:t≠0) (b:ceiling δ (quad u) c*t^2≤1):
    |quotient (changedMass V u c) (Z V u 0) t - (bill V u t/t^2+c*Z V u 0)| ≤
    2*ceiling δ (quad u) c^2*Z V u 0*t^2:=by
  rw [quotient,show c*Z V u 0=(c*t^2*Z V u 0)/t^2 by field_simp,←add_div,←sub_div,abs_div,
    abs_of_pos (sq_pos_of_ne_zero z),div_le_iff₀ (sq_pos_of_ne_zero z)]
  exact (mass_error h hv u c t b).trans_eq (by ring)

end Source
end UV.HeatBulk
