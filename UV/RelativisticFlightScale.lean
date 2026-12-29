import UV.ContinueTwoBandFourier
import UV.Subordination
import UV.StableLevyTruncations

/-! Inverse square-root lapse coordinate v. The unmarked loss and its associated Gaussian integral fix the jump normalization before any choice of representation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m v:ℝ}

def survival (m v:ℝ):=exp (-((m/v)^2))
def loss (m v:ℝ):=1-survival m v

theorem survival_pos (m v:ℝ):0<survival m v:=exp_pos _
theorem survival_le (m v:ℝ):survival m v≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
theorem loss_nn (m v:ℝ):0≤loss m v:=sub_nonneg.mpr (survival_le ..)
theorem loss_le (m v:ℝ):loss m v≤1:=sub_le_self _ (survival_pos ..).le
theorem loss_sq (m v:ℝ):loss m v≤(m/v)^2:=by
  rw [loss,survival,sub_le_comm]
  exact Real.one_sub_le_exp_neg _
theorem loss_m (m:ℝ):Measurable (loss m):=by unfold loss survival;fun_prop

theorem loss_integrable (m:ℝ):IntegrableOn (loss m) (Ioi 0):=by
  have h:IntegrableOn (loss m) (Ioc (0:ℝ) 1):=by
    apply (integrableOn_const (C:=(1:ℝ)) (s:=Ioc (0:ℝ) 1) (μ:=volume) measure_Ioc_lt_top.ne).mono' (loss_m m).aestronglyMeasurable
    exact .of_forall fun x=>by rw [Real.norm_of_nonneg (loss_nn ..)];exact loss_le ..
  have d:IntegrableOn (loss m) (Ioi 1):=by
    have k:=integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zero_lt_one
    apply (k.const_mul (m^2)).mono' (loss_m m).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have p:0<x:=zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (loss_nn ..),Real.rpow_neg p.le,Real.rpow_two,←div_eq_mul_inv,←div_pow]
    exact loss_sq ..
  exact (integrableOn_union.mpr ⟨h,d⟩).mono_set fun x hx=>by
    rcases le_or_gt x 1 with k|k
    · exact Or.inl ⟨hx,k⟩
    exact Or.inr k

theorem weighted_integral (hm:0<m):
    (∫ v:ℝ in Ioi 0,survival m v/v^2)=√π/(2*m):=by
  let f (x:ℝ):=exp (-(m^2)*x^2)
  calc
    _ = ∫ v:ℝ in Ioi 0,(|(-1:ℝ)| * v^((-1:ℝ)-1)) • f (v^(-1:ℝ)):=by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv=>?_
      simp only [abs_neg,abs_one,one_mul,smul_eq_mul,Real.rpow_neg_one]
      rw [show (-1:ℝ)-1= -(2:ℝ) by norm_num,Real.rpow_neg (le_of_lt hv),Real.rpow_two]
      rw [survival,div_pow,div_eq_mul_inv,div_eq_mul_inv,mul_comm]
      simp only [f,inv_pow,neg_mul]
    _ = ∫ v:ℝ in Ioi 0,f v:=integral_comp_rpow_Ioi f (p:=-1) (by norm_num)
    _ = _:=by
      rw [show (∫ v:ℝ in Ioi 0,f v)=√(π/(m^2))/2 from integral_gaussian_Ioi _,
        sqrt_div (by positivity),Real.sqrt_sq hm.le]
      ring


end UV.Flight
