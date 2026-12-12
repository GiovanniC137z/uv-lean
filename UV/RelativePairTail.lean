import UV.RevisionGaussExchange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The two end regions of the straight chord. The timelike phase
enters the current separately and has unit modulus on either rim. -/
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace UV.RelativePair

def kernel (x t : ℝ) := exp (-x*t*(1-t))
def chord (x : ℝ) := ∫ t in (0:ℝ)..1, kernel x t

theorem symmetry (x : ℝ) :
    chord x = 2 * ∫ t in (0:ℝ)..(1/2), kernel x t := by
  have c : Continuous (kernel x) := by unfold kernel; fun_prop
  have h := intervalIntegral.integral_comp_sub_left (kernel x) (a:=0) (b:=1/2) 1
  rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at h
  have eq : (fun t => kernel x (1-t)) = kernel x := by
    funext t; unfold kernel; congr 1; ring
  rw [eq] at h
  rw [chord,←intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 (1/2)) (c.intervalIntegrable _ 1),←h,two_mul]

def scaled (x : ℝ) := (Iic (x/2)).indicator (fun u => exp (-u*(1-u/x)))

theorem scale {x : ℝ} (hx : 0 < x) :
    x * chord x = 2 * ∫ u in Ioi 0, scaled x u := by
  rw [scaled,integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm,Ioi_inter_Iic,
    ←intervalIntegral.integral_of_le (by positivity : 0 ≤ x/2),symmetry,mul_left_comm]
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun u => exp (-u*(1-u/x))) (a:=0) (b:=1/2) x
  rw [mul_zero,show x*(1/2)=x/2 by ring,smul_eq_mul] at h
  rw [←h]
  simp only [mul_div_cancel_left₀ _ hx.ne',kernel, neg_mul]

theorem scaled_limit : Tendsto (fun x => x * chord x) atTop (𝓝 2) := by
  have bound : IntegrableOn (fun u : ℝ => exp (-(u/2))) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff (fun t => exp (-t)) 0
      (by norm_num : (0:ℝ)<1/2)).mpr (by simpa using integrableOn_exp_neg_Ioi 0)
    simpa only [one_div,inv_mul_eq_div] using h
  have h : Tendsto (fun x => ∫ u in Ioi 0, scaled x u) atTop
      (𝓝 (∫ u in Ioi (0:ℝ), exp (-u))) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ bound
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have e : Tendsto (fun x : ℝ => exp (-u*(1-u/x))) atTop (𝓝 (exp (-u))) := by
        simpa using ((tendsto_const_nhds (x:=-u)).mul
          ((tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_nhds.div_atTop
            (f:=fun _ : ℝ => u) tendsto_id))).rexp
      apply e.congr'
      filter_upwards [eventually_ge_atTop (2*u)] with x hx
      unfold scaled
      rw [indicator_of_mem (show u ∈ Iic (x/2) from by rw [mem_Iic];linarith)]
    · exact .of_forall fun x => (Continuous.aestronglyMeasurable
        (by fun_prop : Continuous (fun u => exp (-u*(1-u/x))))).indicator measurableSet_Iic
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hp : 0 < u := hu
      unfold scaled
      by_cases h : u ∈ Iic (x/2)
      · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
        have e : u/x ≤ 1/2 := (div_le_iff₀ hx).mpr (by rw [mem_Iic] at h;linarith)
        nlinarith
      rw [indicator_of_notMem h,norm_zero]
      positivity
  rw [integral_exp_neg_Ioi,neg_zero,exp_zero] at h
  simpa using (h.const_mul 2).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun x hx => (scale hx).symm)

def magnetic (m a S : ℝ) := exp (a*m^2) * chord (a*S)
def electric (m a S : ℝ) := magnetic m a S * (1+2*a*m^2-a*S/2)
def density (e m a S : ℝ) := e^2 * √(1-4*m^2/S) / (12*π^2) *
  (magnetic m a S ^ 2 + 2*m^2/S * electric m a S ^ 2)
def leading (e m a : ℝ) := e^2*m^2 / (6*π^2) * exp (2*a*m^2)

theorem magnetic_limit (m : ℝ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun S => S * magnetic m a S) atTop (𝓝 (exp (a*m^2)/a*2)) := by
  have h := scaled_limit.comp (tendsto_id.atTop_mul_const ha)
  apply (h.const_mul (exp (a*m^2)/a)).congr
  intro S
  simp only [Function.comp_apply,id_eq,magnetic,mul_comm S a]
  field_simp

theorem density_limit (e m : ℝ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun S => S * density e m a S) atTop (𝓝 (leading e m a)) := by
  have h := magnetic_limit m ha
  have z : Tendsto (magnetic m a) atTop (𝓝 0) := by
    apply (h.div_atTop tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with S hS
    simp [hS.ne']
  have el : Tendsto (electric m a) atTop (𝓝 (-exp (a*m^2))) := by
    have w := (z.mul_const (1+2*a*m^2)).sub (h.mul_const (a/2))
    rw [show 0*(1+2*a*m^2) - exp (a*m^2)/a*2*(a/2) = -exp (a*m^2) by field_simp;ring] at w
    apply w.congr
    intro S
    unfold electric
    ring
  have be : Tendsto (fun S : ℝ => √(1-4*m^2/S)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=4*m^2)).div_atTop tendsto_id)).sqrt
  have w := ((be.const_mul (e^2)).div_const (12*π^2)).mul
    ((h.mul z).add ((el.pow 2).const_mul (2*m^2)))
  have exactLimit : e^2*1/(12*π^2) *
      (exp (a*m^2)/a*2*0 + 2*m^2*(-exp (a*m^2))^2) = leading e m a := by
    unfold leading
    rw [show 2*a*m^2 = a*m^2+a*m^2 by ring,exp_add]
    ring
  rw [exactLimit] at w
  apply w.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with S hS
  unfold density
  field_simp


end UV.RelativePair
