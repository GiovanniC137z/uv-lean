import UV.RelativisticFlightJump

/-! The bounded displacement-to-depth ratio costs only one inverse power of the instantaneous depth. The estimate integrates the full Gaussian mixture. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

variable {m a:ℝ}
def fraction (a:ℝ) (z:S):=‖z‖/(a+‖z‖)
theorem frac_nn (h:0<a) (z:S):0≤fraction a z:=by unfold fraction;positivity
theorem frac_le (h:0<a) (z:S):fraction a z≤1:=
  (div_le_one (by positivity)).mpr (le_add_of_nonneg_left h.le)

def fractionPay (a:ℝ) (z:Leap):=loss a⁻¹ z.1*(1+‖z.2‖^2)
theorem frac_cost (h:0<a) {n:ℕ} (b:0<n) (z:Leap):
    fraction a (shift z)^(2*n)≤fractionPay a z:=by
  have l:=frac_nn h (shift z)
  have u:=frac_le h (shift z)
  have c:fraction a (shift z)^2≤(a⁻¹/z.1)^2*‖z.2‖^2:=by
    have f:fraction a (shift z)≤‖shift z‖/a:=
      div_le_div_of_nonneg_left (norm_nonneg _) h (le_add_of_nonneg_right (norm_nonneg _))
    refine (pow_le_pow_left₀ l f 2).trans_eq ?_
    rw [div_pow,shift_squared,div_pow,inv_pow];ring
  have k:fraction a (shift z)^2≤1:=pow_le_one₀ l u
  refine (pow_le_pow_of_le_one l u (show 2≤2*n by omega)).trans ?_
  calc
    _=loss a⁻¹ z.1*fraction a (shift z)^2+survival a⁻¹ z.1*fraction a (shift z)^2:=by
      unfold loss;ring
    _≤loss a⁻¹ z.1*1+survival a⁻¹ z.1*((a⁻¹/z.1)^2*‖z.2‖^2):=
      add_le_add (mul_le_mul_of_nonneg_left k (loss_nn ..))
        (mul_le_mul_of_nonneg_left c (survival_pos ..).le)
    _≤_:=by
      rw [fractionPay,mul_add (loss _ _),←mul_assoc (survival _ _)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (survival_loss ..) (sq_nonneg _))

theorem fraction_i (m a:ℝ):Integrable (fractionPay a) (leaps m):=
  (loss_speed_int m _).mul_prod ((integrable_const _).add (heat_moments 2))

theorem fraction_mass (hm:0<m) (h:0<a):
    (∫ z,fractionPay a z ∂leaps m)≤a⁻¹*(1+second):=by
  rw [show fractionPay a=(fun z=>loss a⁻¹ z.1*(1+‖z.2‖^2)) from rfl,
    integral_prod_mul (loss a⁻¹) (fun z:S=>1+‖z‖^2),loss_speed_mass hm,
    integral_add (integrable_const _) (heat_moments 2),integral_const,
    show heat.real univ=1 by simp,one_smul]
  exact mul_le_mul_of_nonneg_right (psi_bound hm (by positivity)) (add_nonneg zero_le_one second_nn)


end UV.Flight
