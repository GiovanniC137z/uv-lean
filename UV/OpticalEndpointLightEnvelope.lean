import UV.OpticalEndpointLightProbe

/-! An elementary estimate costs two inverse powers of depth and reduces the magnetic square to the transverse spatial sum at one quarter depth. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

open UV.RadialPhoton

theorem decay {r k:ℝ} (h:0<r) (p:0<k):
    depthDifference r k^2≤exp (-(2*(r/4)*k))*exp (-(r*k/2)):=by
  apply (pow_le_pow_left₀ (depth_difference_bounds h.le le_rfl p.le).1
    (show depthDifference r k≤exp (-r*k/2) from sub_le_self _ (exp_pos _).le) 2).trans_eq
  rw [sq,←exp_add,←exp_add]
  congr 1;ring

theorem spend {r k:ℝ} (h:0<r) (p:0<k):
    k^2*exp (-(r*k/2))≤16/r^2:=by
  have b:r*k/4≤exp (r*k/4):=by linarith only [add_one_le_exp (r*k/4)]
  have c:=(pow_le_pow_left₀ (by positivity) b 2)
  rw [div_pow,mul_pow,←exp_nat_mul,show (↑(2:ℕ):ℝ)*(r*k/4)=r*k/2 by push_cast;ring] at c
  rw [exp_neg,←div_eq_mul_inv]
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [c]

theorem compare_item {r k j:ℝ} (e:ℝ) (h:0<r) (q:0<j) (l:j≤k):
    gain r e k^2≤(4*e^2/r^2)*(exp (-(2*(r/4)*j))/j):=by
  have p:=q.trans_le l
  rw [gain_sq _ _ p]
  calc
    _ ≤ e^2*k/4*(exp (-(2*(r/4)*k))*exp (-(r*k/2))) :=
      mul_le_mul_of_nonneg_left (decay h p) (by positivity)
    _ = e^2/4*(k^2*exp (-(r*k/2)))*(exp (-(2*(r/4)*k))/k) := by field_simp
    _ ≤ e^2/4*(16/r^2)*(exp (-(2*(r/4)*j))/j) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (spend h p) (by positivity)) _ (by positivity)
        (by positivity)
      exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left l (by positivity)))) q l
    _ = _ := by ring


end UV.RadialLight
