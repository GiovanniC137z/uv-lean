import UV.MeasuredFinishCharged
import Mathlib.MeasureTheory.Function.L2Space

/-! Zero transfer of a shifted charged reference, and variance splitting
in the physical record probability. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real LocalLaws Filter
open scoped RealInnerProductSpace Topology

theorem reference_maxwell (ν : Measure ℝ) {t : ℝ} (ht : 0<t) (s e F₂ : ℝ) :
    Tendsto (fun X => (e^2*F₂/4)*(heatTrace t X/X)*
      (∫ v,exp (-((s+v)*t)) ∂ν)/t) (𝓝[>] 0)
      (𝓝 (e^2/(48*π^2)*F₂*exp (-(s*t))*(∫ v,exp (-(t*v)) ∂ν)/t)) := by
  let f := fun X : ℝ => ∫ x in (0:ℝ)..1,x*(1-x)*arc (t*X) x
  have cf : Continuous f :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun X x => x*(1-x)*arc (t*X) x) (by unfold Function.uncurry arc; fun_prop) 0 1
  have fz : f 0=1/6 := by
    simp only [f,arc,mul_zero,zero_mul,neg_zero,exp_zero,mul_one]
    have hd (x : ℝ) : HasDerivAt (fun u => u^2/2-u^3/3) (x*(1-x)) x := by
      convert (((hasDerivAt_id' x).pow 2).div_const 2).sub
        (((hasDerivAt_id' x).pow 3).div_const 3) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x : ℝ => x*(1-x))).intervalIntegrable _ _)]
    norm_num
  have h : Tendsto (fun X => heatTrace t X/X) (𝓝[>] 0) (𝓝 (1/(12*π^2))) := by
    have cv := ((cf.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))).div_const (2*π^2)
    rw [fz,show (1:ℝ)/6/(2*π^2)=1/(12*π^2) by ring] at cv
    refine cv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X hX
    have hx : 0<X := hX
    rw [current_trace ht]
    unfold f
    field_simp
  have he : (∫ v,exp (-((s+v)*t)) ∂ν) = exp (-(s*t))*(∫ v,exp (-(t*v)) ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [←exp_add]; congr 1; ring
  rw [he]
  convert ((h.const_mul (e^2*F₂/4)).mul_const (exp (-(s*t))*(∫ v,exp (-(t*v)) ∂ν))).div_const t using 2
  ring

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem record_variance (f : Ω→E) (h : Integrable f μ)
    (h₂ : Integrable (fun x => ‖f x‖^2) μ) :
    (∫ x,‖f x‖^2 ∂μ) = ‖∫ x,f x ∂μ‖^2 + (∫ x,‖f x-(∫ y,f y ∂μ)‖^2 ∂μ) := by
  let a := ∫ y,f y ∂μ
  have eq (x) : ‖f x-a‖^2=‖f x‖^2-2*⟪a,f x⟫+‖a‖^2 := by
    rw [norm_sub_sq_real,real_inner_comm]
  change _ = ‖a‖^2+∫ x,‖f x-a‖^2 ∂μ
  simp_rw [eq]
  have hi := (h.const_inner (𝕜:=ℝ) a).const_mul 2
  have hsub : Integrable (fun x => ‖f x‖^2-2*⟪a,f x⟫) μ := h₂.sub hi
  rw [integral_add hsub (integrable_const _),integral_sub h₂ hi,
    integral_const_mul,integral_inner h,integral_const,measureReal_univ_eq_one,one_smul]
  change _ = ‖a‖^2 + ((∫ x,‖f x‖^2 ∂μ)-2*⟪a,a⟫+‖a‖^2)
  rw [real_inner_self_eq_norm_sq]
  ring

theorem optical_split (z : Ω→ℂ) (h : Integrable z μ)
    (h₂ : Integrable (fun x => ‖z x‖^2) μ) :
    1-‖∫ x,z x ∂μ‖^2 = (∫ x,1-‖z x‖^2 ∂μ) + (∫ x,‖z x-(∫ y,z y ∂μ)‖^2 ∂μ) := by
  rw [integral_sub (integrable_const _) h₂,integral_const,measureReal_univ_eq_one,
    one_smul,record_variance z h h₂]
  ring

end UV.MeasuredFinish
