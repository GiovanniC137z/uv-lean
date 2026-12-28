import UV.ParityFinishOptical

/-! Sharp logarithmic intervals for arbitrary positive anchors.
The signed density need only be measurable and uniformly bounded. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def sharp (b : ℝ → ℝ) (x y : ℝ) := ∫ t in x..y,b t/t
variable {b : ℝ → ℝ} {M x y z : ℝ} (hb : Measurable b) (hm : ∀ v,|b v|≤M)
  (hx : 0<x) (hy : 0<y)
include hb hm hx hy

theorem sharp_int : IntervalIntegrable (fun t => b t/t) volume x y := by
  have h : ContinuousOn (fun t : ℝ => M*t⁻¹) (uIcc x y) := by
    refine continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => ?_)
    exact ((lt_min hx hy).trans_le ht.1).ne'
  apply IntervalIntegrable.mono_fun h.intervalIntegrable (by
    exact (hb.div measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht' := (lt_min hx hy).trans ht.1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos ht',abs_of_nonneg
    (mul_nonneg ((abs_nonneg _).trans (hm 0)) (inv_nonneg.mpr ht'.le)),←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hm _) ht'.le

theorem sharp_asc (h : x≤y) : |sharp b x y|≤M*Real.log (y/x) := by
  have hi := (show ContinuousOn (fun t : ℝ => t⁻¹) (uIcc x y) from
    continuousOn_id.inv₀ fun t ht => ((lt_min hx hy).trans_le ht.1).ne').intervalIntegrable
      (μ:=volume)
  rw [sharp,←Real.norm_eq_abs,intervalIntegral.integral_of_le h,←integral_inv_of_pos hx hy,
    intervalIntegral.integral_of_le h,←integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.1.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hu := hx.trans ht.1
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hu,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hm _) hu.le

theorem sharp_bound : |sharp b x y|≤M*|Real.log (y/x)| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr h))]
    exact sharp_asc hb hm hx hy h
  have hs : sharp b x y= -sharp b y x := intervalIntegral.integral_symm _ _
  rw [hs,abs_neg,←Real.log_inv,inv_div,abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr h))]
  exact sharp_asc hb hm hy hx h

theorem sharp_add (hz : 0<z) : sharp b x y+sharp b y z=sharp b x z :=
  intervalIntegral.integral_add_adjacent_intervals
    (sharp_int hb hm hx hy) (sharp_int hb hm hy hz)

end UV.ParityFinish

end

/-! At each fixed fraction the two endpoint changes have bounded
cost after multiplication by h. The bound also covers fractions
arbitrarily close to zero. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {h M A B R : ℝ} (hh : 0<h) (h1 : h≤1)

include hh h1 in
theorem fraction_log : h*|Real.log (1/h)|≤1 := by
  rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hh).mpr h1))]
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hh)) hh.le
  rw [mul_sub,mul_one,mul_one_div,div_self hh.ne'] at ht
  linarith

theorem dilation_sharp (b : ℝ → ℝ) (hh : 0<h) (A R : ℝ) :
    (∫ S in A..R,h*b (h*S)/S)=h*sharp b (h*A) (h*R) := by
  rw [sharp,←intervalIntegral.smul_integral_comp_mul_left (fun v => b v/v),
    smul_eq_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro S _
  by_cases hs : S=0
  · simp [hs]
  field_simp

variable {b : ℝ → ℝ} (hb : Measurable b) (hm : ∀ v,|b v|≤M)
  (hA : 0<A) (hB : 0<B) (hR : 0<R)

include hb hm hh h1 hR in
theorem fraction_tip :
    |h*sharp b (h*R) R|≤M := by
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  rw [abs_mul,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (sharp_bound hb hm (mul_pos hh hR) hR) hh.le).trans ?_
  rw [show R/(h*R)=1/h by field_simp,mul_left_comm]
  exact mul_le_of_le_one_right hp (fraction_log hh h1)

def loss (M A B : ℝ) := M*(2+|Real.log (A/B)|)

include hb hm hh h1 hA hB hR in
theorem fraction_shift :
    |h*sharp b (h*A) (h*R)-h*sharp b B R|≤loss M A B := by
  have hp : 0≤M := (abs_nonneg _).trans (hm 0)
  have hAB : |h*sharp b B A|≤M*|Real.log (A/B)| := by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (sharp_bound hb hm hB hA)
  have he : h*sharp b (h*A) (h*R)-h*sharp b B R=
      h*sharp b (h*A) A-h*sharp b (h*R) R-h*sharp b B A := by
    linear_combination h*sharp_add hb hm (mul_pos hh hA) (mul_pos hh hR) hR -
      h*sharp_add hb hm (mul_pos hh hA) hA hR + h*sharp_add hb hm hB hA hR
  rw [he,loss]
  refine (abs_sub ..).trans ?_
  linarith [abs_sub (h*sharp b (h*A) A) (h*sharp b (h*R) R),
    fraction_tip hh h1 hb hm hA,fraction_tip hh h1 hb hm hR]

end UV.ParityFinish

end

/-! The shell average with sharp endpoints is absolutely
integrable on the joint shell and Feynman interval. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

open MeasureTheory.Measure
variable {b : ℝ → ℝ} {M A R : ℝ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hA : 0<A)

def line (b : ℝ → ℝ) (S u : ℝ) := parityFeynman u*b (parityFeynman u*S)/S

include hb hm hA

theorem line_int (R : ℝ) : Integrable (Function.uncurry (line b))
    ((volume.restrict (Ioc A R)).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  have hc := (integrable_const (M/A) (μ:=volume.restrict (Ioc A R))).mul_prod
    (integrable_const (1:ℝ) (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  have he : Measurable (Function.uncurry (line b)) := by
    unfold Function.uncurry line parityFeynman;fun_prop
  apply hc.mono' he.aestronglyMeasurable
  have hj : ∀ᵐ p ∂(volume.restrict (Ioc A R)).prod (volume.restrict (Ioo (0:ℝ) 1)),
      p∈Ioc A R ×ˢ Ioo (0:ℝ) 1 := by
    rw [ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with _ hs
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with _ hu using ⟨hs,hu⟩
  filter_upwards [hj] with p hp
  obtain ⟨hh,h1⟩ := parity_feynman_bounds hp.2
  have hs := hA.trans hp.1.1
  simp only [Function.uncurry,line,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos hs,
    abs_mul,abs_of_pos hh]
  exact div_le_div₀ ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (hm _))
    ((abs_nonneg _).trans (hm 0)) hA hp.1.1.le

omit hb hm hA in
theorem line_ae (hR : A≤R) :
    (fun u => ∫ S in Ioc A R,line b S u) =ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun u => parityFeynman u*sharp b (parityFeynman u*A) (parityFeynman u*R)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [←intervalIntegral.integral_of_le hR]
  exact dilation_sharp b (parity_feynman_bounds hu).1 A R

theorem band (hR : A≤R) :
    IntegrableOn (fun u => parityFeynman u*sharp b (parityFeynman u*A) (parityFeynman u*R))
      (Ioo 0 1) ∧
    sharp (parityPhaseCut b) A R=
      ∫ u in Ioo 0 1,parityFeynman u*sharp b (parityFeynman u*A) (parityFeynman u*R) := by
  have hi := line_int hb hm hA R
  have he := line_ae (b:=b) hR
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [←integral_congr_ae he,←integral_integral_swap hi,sharp,intervalIntegral.integral_of_le hR]
  simp only [line,parityPhaseCut,integral_div]

end UV.ParityFinish

end

/-! The difference between the sharp logarithmic intervals is bounded
independently of their upper end. The coefficient is exactly the
integral of u(1−u) divided by twice pi squared. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {M A B R : ℝ}
  (hb : Measurable b) (hm : ∀ v,|b v|≤M) (hA : 0<A) (hB : 0<B) (hR : A≤R)
include hb hm hA hB hR

theorem average_error :
    |sharp (parityPhaseCut b) A R-sharp b B R/6|≤loss M A B := by
  obtain ⟨hi,he⟩ := band hb hm hA hR
  have hf : (∫ u in Ioo 0 1,parityFeynman u)=(1:ℝ)/6 := by
    rw [feynman_interval 0 1 zero_le_one];norm_num
  have hu : IntegrableOn parityFeynman (Ioo 0 1) :=
    Integrable.of_integral_ne_zero (by rw [hf];norm_num)
  rw [he,show sharp b B R/6=(∫ u in Ioo 0 1,parityFeynman u)*sharp b B R by rw [hf];ring,
    ←integral_mul_const,←integral_sub hi (hu.mul_const _),←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=loss M A B) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs]
    exact fraction_shift (parity_feynman_bounds hu).1 (parity_feynman_bounds hu).2 hb hm
      hA hB (hA.trans_le hR)
  simp [Real.volume_real_Ioo]

theorem sharp_average :
    |(∫ S in A..R,(parityPhaseCut b S/(2*Real.pi^2))/S)-
      sharp b B R/(12*Real.pi^2)| ≤ loss M A B/(2*Real.pi^2) := by
  have he (S : ℝ) : parityPhaseCut b S/(2*Real.pi^2)/S=
      parityPhaseCut b S/S/(2*Real.pi^2) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_div,show sharp b B R/(12*Real.pi^2)=
    sharp b B R/6/(2*Real.pi^2) by ring,←sub_div,abs_div,abs_of_pos (by positivity : 0<2*Real.pi^2)]
  exact div_le_div_of_nonneg_right (average_error hb hm hA hB hR) (by positivity)

end UV.ParityFinish

end

/-! Sharp rather than exponential upper limit for the signed
phase. Optical inclusivity gives the lower bound at any fixed
strictly positive reference v, uniformly for large R. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {M A B R m : ℝ} {r : ℕ}

theorem threshold_sharp (hm : 0<m) (hR : m^2≤R) :
    sharp (step m) (m^2) R=Real.log (R/(m^2)) := by
  have hp := sq_pos_of_pos hm
  rw [sharp,←integral_inv_of_pos hp (hp.trans_le hR),
    intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le hR]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  simp [step,hv.1]

theorem compare_sharp (hb : Measurable b) (hM : ∀ v,|b v|≤M)
    (h : Includes b m r) (hA : 0<A) (hR : A≤R) :
    (r:ℝ)*sharp (parityPhaseCut (step m)) A R ≤ sharp (parityPhaseCut b) A R := by
  have hp := hA.trans_le hR
  have ht := (sharp_int (parity_phase_cut_measurable (step_measurable m))
    (parity_phase_cut_bound (step_abs m)) hA hp).1
  have hi := (sharp_int (parity_phase_cut_measurable hb) (parity_phase_cut_bound hM) hA hp).1
  simp only [sharp,intervalIntegral.integral_of_le hR,←integral_const_mul]
  apply integral_mono_ae (ht.const_mul _) hi
  have hs : Ioc A R⊆Ioi (0:ℝ) := fun _ hy => hA.trans hy.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h,ae_restrict_mem measurableSet_Ioc]
    with S hS hS'
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right hS (hA.trans hS'.1).le

theorem sharp_lower (hb : Measurable b) (hM : ∀ v,|b v|≤M)
    (hm : 0<m) (h : Includes b m r) (hB : 0<B) :
    ∃ C : ℝ,∀ R≥m^2,(r:ℝ)*Real.log (R/B)-C≤sharp b B R := by
  let p := m^2
  have hp : 0<p := sq_pos_of_pos hm
  refine ⟨6*(loss M p B+(r:ℝ)*loss 1 p p)+(r:ℝ)*Real.log (p/B),?_⟩
  intro R hR
  have hi := compare_sharp hb hM h hp hR
  have hu := (abs_le.mp (average_error hb hM hp hB hR)).2
  have hl := (abs_le.mp (average_error (step_measurable m) (step_abs m) hp hp hR)).1
  have ht : sharp (step m) p R=Real.log (R/p) := threshold_sharp hm hR
  rw [ht] at hl
  have he : Real.log (R/B)=Real.log (R/p)+Real.log (p/B) := by
    have hs := hp.trans_le hR
    rw [Real.log_div hs.ne' hB.ne',Real.log_div hs.ne' hp.ne',Real.log_div hp.ne' hB.ne']
    ring
  rw [he]
  linarith only [hi,hu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)]

end UV.ParityFinish

end

