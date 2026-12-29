import UV.PhotonLimitLaplace
import UV.OpticalEndpointLightCosine

/-! The exponential observation law and its memoryless identity in integral form. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


def law (a:ℝ):=(volume.restrict (Ioi (0:ℝ))).withDensity (fun x=>ENNReal.ofReal (a*exp (-a*x)))
def abel (a:ℝ) (F:ℝ→ℝ):=∫ t in Ioi (0:ℝ),exp (-a*t)*F t

variable {a:ℝ} (p:0<a)
include p
theorem prob:IsProbabilityMeasure (law a):=by
  refine ⟨?_⟩
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr p) 0).const_mul a)
    (ae_of_all _ (fun _=>by positivity)),integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr p)]
  simp [p.ne']

theorem abel_law (F:ℝ→ℝ):(∫ t,F t ∂law a)=a*abel a F:=by
  rw [law,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),abel,←integral_const_mul]
  have l (t:ℝ):0≤a*exp (-a*t):=by positivity
  simp only [ENNReal.toReal_ofReal (l _),
    smul_eq_mul,mul_assoc]

theorem after (F:ℝ→ℝ) {x:ℝ} (b:0<x):
    (∫ t,(Ioi x).indicator (fun y=>F (y-x)) t ∂law a)=
      exp (-a*x)*(a*abel a F):=by
  rw [abel_law p,abel,abel,←mul_assoc,mul_comm (exp _),mul_assoc]
  congr 1
  rw [←integral_indicator measurableSet_Ioi,←integral_add_right_eq_self _ x,←integral_const_mul,
    ←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h:0<t
  · simp only [indicator_of_mem (show t+x∈Ioi (0:ℝ) by exact add_pos h b),
      indicator_of_mem (show t+x∈Ioi x by exact lt_add_of_pos_left _ h),
      indicator_of_mem (show t∈Ioi (0:ℝ) from h),add_sub_cancel_right,mul_add,Real.exp_add]
    ring
  by_cases u:t+x∈Ioi (0:ℝ)
  · simp only [indicator_of_mem u,indicator_of_notMem (show t+x∉Ioi x by simp [h]),
      indicator_of_notMem (show t∉Ioi (0:ℝ) from h),mul_zero]
  rw [indicator_of_notMem u,indicator_of_notMem (show t∉Ioi (0:ℝ) from h)]

end Spectral
end UV.PhotonLimit
