import UV.LocalNormalHeat

/-! All polynomial spatial weights cost only positive powers of the heat lapse and inverse powers at the origin. The derivative is in the full lapse. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
namespace Jet
variable (j : Jet)

theorem loc_pos (z:S) {t:ℝ} (h:0<t):0≤location z t:=by unfold location;positivity

theorem size (z:S) {t:ℝ} (h:0<t):
    1+‖z‖≤4*(1+t)*(1+location z t):=by
  have a:4*t*location z t=‖z‖^2:=by unfold location;field_simp
  nlinarith [sq_nonneg (1-‖z‖),loc_pos z h]

theorem lapse {t:ℝ} (h:0<t):t^(-j.power)≤(1+t⁻¹)^3:=by
  rw [rpow_neg h.le,←inv_rpow h.le]
  refine (rpow_le_rpow (by positivity) (by linarith:t⁻¹≤1+t⁻¹) j.power_lo).trans ?_
  simpa using rpow_le_rpow_of_exponent_le (by simp [h.le]:1≤1+t⁻¹) j.power_hi

theorem relative (z:S) {t:ℝ} (h:0<t):
    1+‖(-j.power+location z t)/t‖≤4*(1+t⁻¹)*(1+location z t):=by
  rw [div_eq_mul_inv,norm_mul,Real.norm_of_nonneg (by positivity:0≤t⁻¹)]
  have p:=loc_pos z h
  have a:=norm_add_le (-j.power) (location z t)
  rw [norm_neg,Real.norm_of_nonneg j.power_lo,Real.norm_of_nonneg p] at a
  have e:=mul_le_mul_of_nonneg_right (a.trans (add_le_add_right j.power_hi _))
    (by positivity:0≤t⁻¹)
  nlinarith [show 0≤t⁻¹*location z t by positivity,show 0≤t⁻¹ by positivity]

theorem scale (z:S) {t:ℝ} (h:0<t):
    ‖j.K z t‖+‖deriv (j.K z) t‖≤
    (1+‖z‖)*C*(1+t⁻¹)^4*4*((1+location z t)*exp (-location z t)):=by
  have p:=C_pos
  have q:=loc_pos z h
  rw [(j.derivative z h).deriv,norm_mul,←mul_one_add,K,norm_mul,norm_mul,norm_mul,
    Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg (by positivity:0≤t^(-j.power))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_right (j.coeff_le z) p.le)
    (j.lapse h) (by positivity) (by positivity)) (exp_pos _).le)
    (j.relative z h) (by positivity) (by positivity)).trans_eq ?_
  ring

end Jet
end UV.LocalNormal
