import UV.OpticalEndpointCircleNoise

/-! Increment estimates for Brownian clock time, including the endpoint at zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

open private UV.WilsonCharge.difference_variance from UV.WilsonPhotonProcess

def bar (t : ℝ) : V :=
  indicatorConstLp 2 (measurableSet_Ioc (a:=0) (b:=t)) measure_Ioc_lt_top.ne 1

theorem overlap {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    inner ℝ (bar s) (bar t)=min s t := by
  rw [bar,bar,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
    Ioc_inter_Ioc,max_self,Real.volume_real_Ioc,sub_zero,max_eq_left (le_min hs ht)]

theorem distance {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    ‖bar s-bar t‖^2=|s-t| := by
  rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,
    overlap hs ht,overlap hs hs,overlap ht ht,min_self,min_self]
  rcases le_total s t with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem second {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    Integrable (fun z => (z (bar s)-z (bar t))^2) noise ∧
    (∫ z,(z (bar s)-z (bar t))^2 ∂noise)=|s-t| := by
  rw [←distance hs ht]
  exact UV.WilsonCharge.difference_variance (osPositiveProcess_wick Q noise cylindrical) _ _

def fourthConstant := ∫ y : ℝ, y^4 ∂gaussianReal 0 1

theorem fourth_nonneg : 0≤fourthConstant :=
  integral_nonneg (fun _=> by positivity)

theorem fourth (x y : V) :
    Integrable (fun z => (z x-z y)^4) noise ∧
    (∫ z,(z x-z y)^4 ∂noise)=fourthConstant*(‖x-y‖^2)^2 := by
  have step : noise.map (fun z => z x-z y) =
      (gaussianReal 0 1).map (fun a : ℝ=> ‖x-y‖*a) := by
    have he : (fun z : Noise=>z (x-y)) =ᵐ[noise] (fun z=>z x-z y) := sub_eval x y
    rw [Measure.map_congr he.symm,scalar,gaussianReal_map_const_mul,mul_zero,mul_one]
  have m : Measurable (fun z : Noise=> z x-z y) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have m' : Measurable (fun a : ℝ=> ‖x-y‖*a) := by fun_prop
  have m4 : Measurable (fun a : ℝ=> a^4) := by fun_prop
  have i4 : Integrable (fun a : ℝ=> a^4) (gaussianReal 0 1) := by
    have h : MemLp id (↑(4:ℕ)) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal (μ:=0) (v:=1) 4)
    simpa only [id_eq,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using
      h.integrable_norm_pow (by decide)
  constructor
  · apply (integrable_map_measure m4.aestronglyMeasurable m.aemeasurable).mp
    rw [step,integrable_map_measure m4.aestronglyMeasurable m'.aemeasurable]
    simpa only [Function.comp_def,mul_pow] using i4.const_mul (‖x-y‖^4)
  · rw [←integral_map m.aemeasurable m4.aestronglyMeasurable,step,
      integral_map m'.aemeasurable m4.aestronglyMeasurable]
    simp only [mul_pow,integral_const_mul,fourthConstant]
    ring

theorem tail {s t : ℝ} (hs : 0≤s) (ht : 0≤t) {δ : ℝ} (hδ : 0<δ) :
    noise.real {z | δ≤|z (bar s)-z (bar t)|} ≤ fourthConstant*(s-t)^2/δ^4 := by
  obtain ⟨hi,b⟩ := fourth (bar s) (bar t)
  rw [distance hs ht,sq_abs] at b
  apply (le_div_iff₀ (pow_pos hδ 4)).mpr
  have bd := mul_meas_ge_le_integral_of_nonneg (μ:=noise) (.of_forall fun z => by positivity) hi (δ^4)
  have inc : {z : Noise | δ≤|z (bar s)-z (bar t)|} ⊆
      {z : Noise | δ^4≤(z (bar s)-z (bar t))^4} := fun z hz => by
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ hδ.le hz 4
  exact (mul_comm ..).le.trans ((mul_le_mul_of_nonneg_left (measureReal_mono inc)
    (pow_nonneg hδ.le _)).trans (bd.trans_eq b))

end CircleClock

end UV.OpticalMoment
