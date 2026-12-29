import UV.HeatBulkMidpoint
import UV.HeatBulkRootTilt

/-! Linearizing the marked exponential costs a fourth-order error in the source. The log only has to be bounded above and satisfy the central comparison. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
namespace Source
variable {n:ℕ} {V:Cube n→ℝ} {δ:ℝ}

def ceiling (δ q c:ℝ):=δ*q+|c|
def bill (V:Cube n→ℝ) (u:Cube n) (t:ℝ):=
  ∫ x,diff V x (t • u)*tilt V u 0 x
def changedMass (V:Cube n→ℝ) (u:Cube n) (c t:ℝ):=Z (changed V u c t) u 0
variable (h:Curvature V δ) (hv:BoundedLog V) (u:Cube n) (c t:ℝ)
include h
theorem diff_size (x:Cube n):|diff V x (t • u)|≤δ*quad u*t^2:=by
  have a:=h x (t • u)
  rw [quad_smul] at a
  exact a.trans_eq (by ring)
theorem mark_size (x:Cube n):|mark V u c t x|≤ceiling δ (quad u) c*t^2:=by
  rw [mark,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have a:=abs_add_le (diff V x (t • u)) (c*t^2)
  rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at a
  unfold ceiling
  linarith only [a,diff_size h u t x,abs_nonneg (diff V x (t • u)),mul_nonneg (abs_nonneg c) (sq_nonneg t)]

theorem mark_close (b:ceiling δ (quad u) c*t^2≤1) (x:Cube n):
    |2*(exp (mark V u c t x)-1)-(diff V x (t • u)+c*t^2)|≤2*(ceiling δ (quad u) c*t^2)^2:=by
  have z:=mark_size h u c t x
  have l:=Real.abs_exp_sub_one_sub_id_le (z.trans b)
  have f:=pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at f
  rw [show diff V x (t • u)+c*t^2=2*mark V u c t x by unfold mark;ring,←mul_sub,abs_mul,
    abs_of_pos (by norm_num:(0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (l.trans f) (by norm_num)

include hv in
theorem bill_int:Integrable (fun x=>diff V x (t • u)*tilt V u 0 x):=by
  have a:Continuous (fun x=>diff V x (t • u)):=by unfold diff;have :=hv.cont;fun_prop
  have i:=tilt_light hv u 0
  exact ((light_int i).const_mul (δ*quad u*t^2)).mono'
    (a.mul i.cont).aestronglyMeasurable (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (i.pos x)]
      exact mul_le_mul_of_nonneg_right (diff_size h u t x) (i.pos x).le)

end Source
end UV.HeatBulk
