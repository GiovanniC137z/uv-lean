import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import UV.ContinueOrderedTorusShell
import UV.ContinueTwoBandFourierVertexCell
import UV.ContinueOrderedCurrent
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases

/-! The carrier-time white noise has a complete orthonormal system with continuous representatives. This makes each projected Coulomb potential a genuine continuous input of the slab determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open TopologicalSpace InnerProductSpace
abbrev Signal := Lp ℝ 2 (volume : Measure ℝ)

def regular : Submodule ℝ Signal where
  carrier := {h | ∃ f : ℝ → ℝ, Continuous f ∧ f =ᵐ[volume] h}
  zero_mem' := ⟨0,continuous_zero,(Lp.coeFn_zero ℝ 2 volume).symm⟩
  add_mem' := by
    rintro x y ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g,hf.add hg,?_⟩
    exact (ef.add eg).trans (Lp.coeFn_add x y).symm
  smul_mem' := by
    rintro c x ⟨f,hf,ef⟩
    refine ⟨fun t => c*f t,continuous_const.mul hf,?_⟩
    filter_upwards [Lp.coeFn_smul c x,ef] with t h ht
    simp [h,ht]

theorem regular_dense : Dense (regular:Set Signal) := by
  apply (Lp.boundedContinuousFunction_dense ℝ (volume : Measure ℝ)
    (p:=2) (by norm_num)).mono
  intro x hx
  obtain ⟨f,hf⟩ := Lp.mem_boundedContinuousFunction_iff.mp hx
  have h := (f.toContinuousMap.coeFn_toAEEqFun volume).symm
  rw [hf] at h
  exact ⟨f,f.continuous,h⟩

open scoped ENNReal
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

local instance : SecondCountableTopology Signal :=
  Lp.SecondCountableTopology (p:=2) (E:=ℝ) (μ:=(volume:Measure ℝ))
local instance : SeparableSpace regular := by
  change SeparableSpace {x : Signal // x∈regular}
  infer_instance

def seq (j : ℕ) : Signal := (denseSeq regular j).val
theorem seq_dense : DenseRange seq := by
  have h : DenseRange (fun x : regular => (x.val : Signal)) := by
    exact regular_dense.mono (by intro x hx; exact ⟨⟨x,hx⟩,rfl⟩)
  exact h.comp (denseRange_denseSeq _) continuous_subtype_val

def steps := gramSchmidtNormed ℝ seq
abbrev Tone := {j : ℕ // steps j≠0}

theorem step_span : Submodule.span ℝ (range steps) = Submodule.span ℝ (range seq) :=
  (span_gramSchmidtNormed_range (𝕜:=ℝ) seq).trans (span_gramSchmidt ℝ seq)

theorem steps_regular (j : ℕ) : steps j ∈ regular := by
  have h : Submodule.span ℝ (range steps) ≤ regular := by
    rw [step_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (denseSeq regular i).property)
  exact h (Submodule.subset_span (mem_range_self j))

def tone (j : Tone) := steps j.val
theorem tone_orthogonal : Orthonormal ℝ tone :=
  gramSchmidtNormed_orthonormal' (𝕜:=ℝ) seq

theorem tone_complete :
    ⊤ ≤ (Submodule.span ℝ (range tone)).topologicalClosure := by
  have h : Submodule.span ℝ (range seq) ≤ Submodule.span ℝ (range tone) := by
    rw [← step_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    by_cases hj : steps j=0
    · rw [hj]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  intro x _
  exact closure_mono (show range seq ⊆ (Submodule.span ℝ (range tone) : Set Signal) from
    fun _ hx => h (Submodule.subset_span hx)) (seq_dense x)

def clockBasis : HilbertBasis Tone ℝ Signal :=
  HilbertBasis.mk tone_orthogonal tone_complete

theorem regular_basis (j : Tone) : clockBasis j ∈ regular := by
  rw [clockBasis,HilbertBasis.coe_mk]
  exact steps_regular j.val

def sound (j : Tone) : ℝ → ℝ := (regular_basis j).choose
theorem sound_cont (j : Tone) : Continuous (sound j) := (regular_basis j).choose_spec.1
theorem sound_ae (j : Tone) : sound j =ᵐ[volume] clockBasis j := (regular_basis j).choose_spec.2

end UV.SlabPhoton.Vacuum

end

/-! The full-line oscillator. The overlap of the two one-sided impulse responses is the two-sided Maxwell Green function. No time circle or carrier-time damping is introduced. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open Real
open scoped RealInnerProductSpace

def pulse (k t s : ℝ) : ℝ := if s ≤ t then exp (k*(s-t)) else 0
variable {k : ℝ} (hk : 0<k) (t u : ℝ)

theorem pulse_measurable (k t : ℝ) : Measurable (pulse k t) :=
  Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

theorem pulse_nn (k t s : ℝ) : 0 ≤ pulse k t s := by
  unfold pulse
  split <;> positivity

theorem pulse_factor (k t : ℝ) :
    pulse k t = (Iic t).indicator (fun s => exp (-k*t)*exp (k*s)) := by
  ext s
  simp only [pulse,indicator,mem_Iic,← exp_add]
  ring_nf

include hk
theorem pulse_int : Integrable (pulse k t) := by
  rw [pulse_factor]
  rw [integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_mul_Iic hk t).const_mul _

theorem pulse_area : (∫ s,pulse k t s)=1/k := by
  rw [pulse_factor,integral_indicator measurableSet_Iic,integral_const_mul,
    integral_exp_mul_Iic hk,←mul_div_assoc,←exp_add]
  ring_nf
  simp

theorem pulse_le (s : ℝ) : pulse k t s ≤ 1 := by
  unfold pulse
  split
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith))
  norm_num

theorem pulse_mem : MemLp (pulse k t) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq (pulse_measurable k t).aestronglyMeasurable).mpr
  refine (pulse_int hk t).mono' ((pulse_measurable k t).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun s => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [pulse_nn k t s,pulse_le hk t s]

def source (hk : 0<k) (t : ℝ) : Signal := (pulse_mem hk t).toLp _
theorem source_ae : ⇑(source hk t) =ᵐ[volume] pulse k t := (pulse_mem hk t).coeFn_toLp

theorem pulse_overlap (h : t≤u) :
    ⟪source hk t,source hk u⟫=exp (k*(t-u))/(2*k) := by
  rw [L2.inner_def]
  calc
    _ = ∫ s,pulse (2*k) t s*exp (k*(t-u)) := by
      apply integral_congr_ae
      filter_upwards [source_ae hk t,source_ae hk u] with s ht hu
      rw [ht,hu,RCLike.inner_apply,conj_trivial]
      by_cases hs : s≤t
      · simp only [pulse,if_pos hs,if_pos (hs.trans h),←exp_add]
        ring_nf
      simp [pulse,hs]
    _ = _ := by
      rw [integral_mul_const,pulse_area (by positivity)]
      ring

theorem green :
    ⟪source hk t,source hk u⟫=exp (-k*|t-u|)/(2*k) := by
  rcases le_total t u with h|h
  · rw [pulse_overlap hk t u h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring_nf
  rw [real_inner_comm,pulse_overlap hk u t h,abs_of_nonneg (sub_nonneg.mpr h)]
  ring_nf

theorem source_sq : ‖source hk t‖^2=1/(2*k) := by
  rw [← real_inner_self_eq_norm_sq,green]
  simp

theorem source_cont : Continuous (source hk) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hd (y) : dist (source hk y) (source hk x) =
      √(1/(2*k)-2*(exp (-k*|y-x|)/(2*k))+1/(2*k)) := by
    rw [dist_eq_norm,←Real.sqrt_sq (norm_nonneg _),norm_sub_sq_real,source_sq,source_sq,green]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simp_rw [hd]
  have hc : Continuous (fun y : ℝ => √(1/(2*k)-2*(exp (-k*|y-x|)/(2*k))+1/(2*k))) := by fun_prop
  have h : √(1/(2*k)-2*(exp (-k*|x-x|)/(2*k))+1/(2*k))=0 := by
    rw [sub_self,abs_zero,mul_zero,exp_zero,show 1/(2*k)-2*(1/(2*k))+1/(2*k)=0 by ring,
      Real.sqrt_zero]
  exact h ▸ hc.continuousAt (x:=x)

end UV.SlabPhoton.Vacuum

end

/-! A weighted square inequality on the full time line. This form also applies to the signed difference of two oscillator responses. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
theorem discriminant {m a b : ℝ} (hm : 0≤m)
    (h : ∀ t : ℝ, 2*t*a ≤ t^2*m+b) : a^2≤m*b := by
  rcases hm.eq_or_lt with he|hp
  · subst m
    by_cases ha : a=0
    · simp [ha]
    have hx := h ((b+1)/(2*a))
    have eq : 2*((b+1)/(2*a))*a=b+1 := by field_simp
    linarith
  have hx := h (a/m)
  field_simp at hx
  nlinarith

theorem weighted {k f : X → ℝ} (hk : Integrable k μ)
    (hf : Integrable (fun x => |k x| *f x^2) μ) :
    (∫ x,k x*f x ∂μ)^2 ≤ (∫ x,|k x| ∂μ)*(∫ x,|k x| *f x^2 ∂μ) := by
  by_cases hv : Integrable (fun x => k x*f x) μ
  · apply discriminant (integral_nonneg fun x => abs_nonneg _)
    intro t
    rw [←integral_const_mul,←integral_const_mul,← integral_add (hk.abs.const_mul _) hf]
    apply integral_mono (hv.const_mul _) ((hk.abs.const_mul _).add hf)
    intro x
    dsimp only
    by_cases h : 0≤k x
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sq_nonneg (t-f x))]
    rw [abs_of_neg (not_le.mp h)]
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_le.mp h).le) (sq_nonneg (t+f x))]
  rw [integral_undef hv]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  exact mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
    (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))

def Budget (μ : Measure X) (f : X → ℝ) (a : ℝ) :=
  Integrable (fun x => f x^2) μ ∧ (∫ x,f x^2 ∂μ)≤a

theorem Budget.weaken {a b : ℝ} {f : X → ℝ} (h : Budget μ f a) (hab : a≤b) :
    Budget μ f b := ⟨h.1,h.2.trans hab⟩

theorem Budget.congr {a : ℝ} {f g : X → ℝ} (h : Budget μ f a)
    (e : ∀ x,f x=g x) : Budget μ g a := funext e ▸ h

theorem Budget.scale {a : ℝ} {f : X → ℝ} (h : Budget μ f a) (c : ℝ) :
    Budget μ (fun x => c*f x) (c^2*a) := by
  simp only [Budget,mul_pow,integral_const_mul]
  exact ⟨h.1.const_mul _,mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)⟩

theorem Budget.add {a b : ℝ} {f g : X → ℝ} (h : Budget μ f a) (k : Budget μ g b)
    (hf : Measurable f) (hg : Measurable g) :
    Budget μ (fun x => f x+g x) (2*(a+b)) := by
  have hm (x) : ‖(f x+g x)^2‖≤2*(f x^2+g x^2) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x-g x)]
  have hi := (h.1.add'' k.1).const_mul 2
  have hs := hi.mono' (f:=fun x => (f x+g x)^2)
    ((hf.add hg).pow_const 2).aestronglyMeasurable (ae_of_all _ hm)
  refine ⟨hs,(integral_mono hs hi (fun x => (le_abs_self _).trans (hm x))).trans ?_⟩
  simp only [integral_const_mul,integral_add h.1 k.1]
  linarith [h.2,k.2]

end UV.SlabPhoton.Vacuum

end

/-! Time translation preserves Lebesgue measure on the line. Cauchy–Schwarz and Fubini give the needed L¹ to L² convolution estimate, including a proof of integrability. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {F K f : ℝ → ℝ} {M : ℝ}

theorem Budget.shift (hf : Budget volume f M) (u : ℝ) :
    Budget volume (fun t => f (t+u)) M := by
  refine ⟨hf.1.comp_add_right u,?_⟩
  exact (integral_add_right_eq_self (fun s => f s^2) u).le.trans hf.2

theorem young (hk : Integrable K) (hm : Measurable K) (hf : Measurable f)
    (hs : Budget volume f M) (hF : Measurable F)
    (he : ∀ t,F t=∫ s,K s*f (t+s)) :
    Budget volume F ((∫ s,|K s|)^2*M) := by
  let W (t s : ℝ) := |K s| *f (t+s)^2
  have h (s) : (∫ t,W t s)=|K s| *(∫ t,f t^2) := by
    dsimp only [W]
    rw [integral_const_mul,integral_add_right_eq_self (fun s => f s^2)]
  have hw : Integrable (Function.uncurry W) (volume.prod volume) := by
    apply (integrable_prod_iff' (by unfold Function.uncurry W; fun_prop)).mpr
    refine ⟨ae_of_all _ fun s => (hs.shift s).1.const_mul _,?_⟩
    have hh (t s) : ‖W t s‖=W t s :=
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    simp only [Function.uncurry_apply_pair,hh,h]
    exact hk.abs.mul_const _
  let A := ∫ s, |K s|
  have hj : ∀ᵐ t : ℝ, ‖F t ^ 2‖ ≤ A * ∫ s,W t s := by
    filter_upwards [hw.prod_right_ae] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _),he]
    exact weighted (f:=fun s => f (t+s)) hk ht
  have hi := hw.integral_prod_left.const_mul A
  have ht := hi.mono' (hF.pow_const 2).aestronglyMeasurable hj
  refine ⟨ht,(integral_mono_ae ht hi ?_).trans ?_⟩
  · filter_upwards [hj] with t hv
    exact (le_abs_self _).trans hv
  simp only [Function.uncurry_apply_pair,integral_const_mul,integral_integral_swap hw,h,
    integral_mul_const,A]
  rw [←mul_assoc,←sq]
  exact mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)

end UV.SlabPhoton.Vacuum

end

/-! The total variation of the moving oscillator response is at most twice the time lag. This removes the inverse frequency in the carrier translation estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open Real
open scoped RealInnerProductSpace
variable {k : ℝ} (hk : 0<k) (t u : ℝ)

include hk
theorem pulse_lag_le (h : t≤u) :
    (∫ s,|pulse k t s-pulse k u s|) ≤ 2*(u-t) := by
  let c := exp (k*(t-u))
  have hc : c≤1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h))
  have he (s) : |pulse k t s-pulse k u s|=pulse k t s+pulse k u s-2*c*pulse k t s := by
    by_cases hs : s≤t
    · have hh : pulse k u s=c*pulse k t s := by
        simp only [pulse,if_pos hs,if_pos (hs.trans h),c,←exp_add]
        ring_nf
      rw [hh,abs_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (pulse_nn ..) hc))]
      ring
    rw [show pulse k t s=0 by simp [pulse,hs]]
    simp [abs_of_nonneg (pulse_nn k u s)]
  simp_rw [he]
  rw [integral_sub ((pulse_int hk t).add'' (pulse_int hk u)) ((pulse_int hk t).const_mul _),
    integral_add (pulse_int hk t) (pulse_int hk u),integral_const_mul,
    pulse_area hk,pulse_area hk]
  have hc' : k*(t-u)+1≤c := Real.add_one_le_exp _
  field_simp
  linarith

theorem pulse_lag :
    (∫ s,|pulse k t s-pulse k u s|) ≤ 2*|t-u| := by
  rcases le_total t u with h|h
  · rw [abs_sub_comm t u,abs_of_nonneg (sub_nonneg.mpr h)]
    exact pulse_lag_le hk _ _ h
  simp_rw [abs_sub_comm (pulse k t _) (pulse k u _)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact pulse_lag_le hk _ _ h

def response (hk : 0<k) (x : Signal) (t : ℝ) := ⟪x,source hk t⟫
theorem response_cont (x : Signal) : Continuous (response hk x) :=
  continuous_const.inner (source_cont hk)

theorem response_pair (x : Signal) :
    Integrable (fun s => pulse k t s*x s) ∧ response hk x t = ∫ s,pulse k t s*x s := by
  have he : (fun s => ⟪x s,source hk t s⟫) =ᵐ[volume] fun s => pulse k t s*x s := by
    filter_upwards [source_ae hk t] with s hs
    rw [hs,RCLike.inner_apply,conj_trivial]
  exact ⟨(L2.integrable_inner (𝕜:=ℝ) x (source hk t)).congr he,
    (L2.inner_def x (source hk t)).trans (integral_congr_ae he)⟩

theorem response_rotate (x : Signal) :
    Integrable (fun s => pulse k t s*x (u+s)) ∧
      response hk x (u+t)=∫ s,pulse k t s*x (u+s) := by
  have he : (fun s => pulse k t s*x (u+s))=
      (fun s => pulse k (u+t) (u+s)*x (u+s)) := by
    ext s
    simp only [pulse,add_le_add_iff_left,add_sub_add_left_eq_sub]
  rw [he]
  exact ⟨(response_pair hk (u+t) x).1.comp_add_left u,
    (response_pair hk (u+t) x).2.trans
      (integral_add_left_eq_self (fun s => pulse k (u+t) s*x s) u).symm⟩

end UV.SlabPhoton.Vacuum

end

/-! The translation and size estimates in the white metric. The latter costs one inverse spatial frequency, while the former is uniform down to the gap. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace

theorem signal_square (x : Signal) : (∫ t,x t^2)=‖x‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun s => by
    dsimp only
    rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs])

theorem signal_budget (x : Signal) : Budget volume x (‖x‖^2) :=
  ⟨(Lp.memLp x).integrable_sq,(signal_square x).le⟩

variable {k : ℝ} (hk : 0<k) (x : Signal)
theorem response_size :
    Budget volume (response hk x) ((1/k)^2*‖x‖^2) := by
  have hv (t : ℝ) : response hk x t=∫ s,pulse k 0 s*x (t+s) := by
    simpa only [add_zero] using (response_rotate hk 0 t x).2
  have h := young (pulse_int hk 0) (pulse_measurable k 0) (Lp.stronglyMeasurable x).measurable
    (signal_budget x) (response_cont hk x).measurable hv
  simpa only [abs_of_nonneg (pulse_nn k 0 _),pulse_area hk] using h

theorem response_move (u v : ℝ) :
    Budget volume (fun t => response hk x (t+u) - response hk x (t+v))
      ((2*|u-v|)^2*‖x‖^2) := by
  let K (s) := pulse k u s - pulse k v s
  have he (t : ℝ) : response hk x (t+u)-response hk x (t+v) = ∫ s,K s*x (t+s) := by
    simp only [K,sub_mul]
    rw [integral_sub (response_rotate hk u t x).1 (response_rotate hk v t x).1,
      (response_rotate hk u t x).2,(response_rotate hk v t x).2]
  have hm : Measurable (fun t => response hk x (t+u) - response hk x (t+v)) := by
    have hc := response_cont hk x
    fun_prop
  have h := young (K:=K) ((pulse_int hk u).sub (pulse_int hk v))
    ((pulse_measurable k u).sub (pulse_measurable k v))
    (Lp.stronglyMeasurable x).measurable (signal_budget x) hm he
  exact h.weaken (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) (pulse_lag hk u v) 2) (sq_nonneg _))

end UV.SlabPhoton.Vacuum

end

/-! A vertical leg is an oriented time indicator. Its self-pair is its duration, and its pairing with every projected signal is the actual integral of the scalar potential. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable (u v : ℝ)

def strip (u v : ℝ) : Signal :=
  indicatorConstLp 2 (measurableSet_Ioc (a:=u) (b:=v)) measure_Ioc_lt_top.ne 1

def gate (u v : ℝ) := if u≤v then strip u v else -strip v u

theorem strip_sq (h : u≤v) : ‖strip u v‖^2=v-u := by
  rw [← real_inner_self_eq_norm_sq,strip,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    inter_self,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h)]

theorem gate_sq : ‖gate u v‖^2=|v-u| := by
  unfold gate
  split
  next h => rw [strip_sq u v h,abs_of_nonneg (sub_nonneg.mpr h)]
  next h =>
    rw [norm_neg,strip_sq v u (le_of_not_ge h),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]

theorem gate_test (x : Signal) : ⟪x,gate u v⟫=∫ s in u..v,x s := by
  rw [real_inner_comm,gate]
  split
  next h =>
    rw [strip,L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_le h]
  next h =>
    rw [inner_neg_left,strip,L2.inner_indicatorConstLp_one,intervalIntegral.integral_of_ge
      (le_of_not_ge h)]

theorem gate_sound (j : Tone) : ⟪clockBasis j,gate u v⟫=∫ s in u..v,sound j s := by
  rw [gate_test]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [sound_ae j] with t ht
  exact fun _ => ht.symm

theorem primitive_move {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in u..v,f s)=(∫ s in (0:ℝ)..v,f s)-(∫ s in (0:ℝ)..u,f s) := by
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)))

theorem primitive_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t => ∫ s in (0:ℝ)..t,f s) :=
  continuous_iff_continuousAt.mpr fun t => (hf.integral_hasStrictDerivAt 0 t).continuousAt

theorem gate_size_up {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hi : Budget volume f M) (h : u≤v) :
    Budget volume (fun t => ∫ s in (t+u)..(t+v),f s) ((v-u)^2*M) := by
  let K : ℝ → ℝ := (Ioc u v).indicator (fun _ => 1)
  have hk : Integrable K :=
    (integrableOn_const (C := (1:ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  have hn (s) : |K s|=K s := abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
  have he (t : ℝ) : (∫ s in (t+u)..(t+v),f s) = ∫ s,K s*f (t+s) := by
    rw [←intervalIntegral.integral_comp_add_left,intervalIntegral.integral_of_le h]
    simp only [K,indicator_mul_left,one_mul,integral_indicator measurableSet_Ioc]
  have hm : Measurable (fun t => ∫ s in (t+u)..(t+v),f s) := by
    simp_rw [fun t => primitive_move (t+u) (t+v) hf]
    exact ((primitive_cont hf).comp (continuous_id.add continuous_const)).measurable.sub
      ((primitive_cont hf).comp (continuous_id.add continuous_const)).measurable
  have hz := young hk (measurable_const.indicator measurableSet_Ioc) hf.measurable hi hm he
  have ha : (∫ s,|K s|)=v-u := by
    simp_rw [hn]
    simp [K,Real.volume_real_Ioc,h]
  rwa [ha] at hz

theorem gate_size {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hi : Budget volume f M) :
    Budget volume (fun t => ∫ s in (t+u)..(t+v),f s) ((v-u)^2*M) := by
  rcases le_total u v with h|h
  · exact gate_size_up u v hf hi h
  have hz := (gate_size_up v u hf hi h).scale (-1)
  rw [neg_one_sq,one_mul,sub_sq_comm u v] at hz
  exact hz.congr (fun t => by rw [neg_one_mul,intervalIntegral.integral_symm])

end UV.SlabPhoton.Vacuum

end

/-! Spatial modes on the actual half-open physical cell. Both signs of the lattice and both real quadratures will be used with Lebesgue normalization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Mode := {n : OrderedHopWinding // n ≠ 0}
def side (R : ℝ) := 2*π*R
def cube (R : ℝ) := twoBandTorusCell (side R) (side R) (side R)
def box (R : ℝ) : Measure Spatial := volume.restrict (cube R)
def vol (R : ℝ) := (box R).real univ
def unitMass (R : ℝ) := (√(vol R))⁻¹
def full (R : ℝ) := (volume : Measure ℝ).prod (box R)
def slab (L R : ℝ) := twoBandSlabMeasure L (side R) (side R) (side R)
def p (R : ℝ) (k : Mode) := orderedTorusMomentum (fun _ => 1/R) k.val
def freq (R : ℝ) (k : Mode) := ‖p R k‖
def gain (R a : ℝ) (k : Mode) := exp (-a*freq R k)
def harmonic (R : ℝ) (k : Mode) := spatialWave (p R k)

variable {R : ℝ} (hr : 0<R)
theorem slab_prod (L R : ℝ) :
    slab L R=(volume.restrict (Icc (-L) L)).prod (box R) := by
  rw [box,Measure.prod_restrict]
  rfl

theorem mass (R : ℝ) : volume (cube R)=ENNReal.ofReal (side R)^3 := by
  let A := Set.univ.pi (fun _ : Fin 3 => Ico (0:ℝ) (side R))
  have he : cube R = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' A := by
    ext x
    simp [cube,twoBandTorusCell,A,Fin.forall_fin_succ]
  have hm : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  rw [he,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet]
  simp [A,Real.volume_pi_Ico]

instance (R : ℝ) : IsFiniteMeasure (box R) := by
  apply isFiniteMeasure_restrict.mpr
  rw [mass]
  finiteness

instance (R : ℝ) : SFinite (full R) := by unfold full;infer_instance
instance (L R : ℝ) : IsFiniteMeasure (slab L R) := by unfold slab;infer_instance

include hr
theorem side_pos : 0<side R := by unfold side;positivity
theorem vol_eq : vol R=side R ^ 3 := by
  rw [vol,measureReal_def,box,Measure.restrict_apply_univ,mass,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (side_pos hr).le]

theorem vol_pos : 0<vol R := by rw [vol_eq hr];exact pow_pos (side_pos hr) _

theorem normalize : unitMass R^2 * vol R=1 := by
  rw [unitMass,inv_pow,Real.sq_sqrt (vol_pos hr).le,inv_mul_cancel₀ (vol_pos hr).ne']

theorem freq_gap (k : Mode) : 1/R ≤ freq R k :=
  ordered_torus_gap (one_div_pos.mpr hr) (fun _ => le_rfl) k.property

theorem freq_pos (k : Mode) : 0<freq R k :=
  (one_div_pos.mpr hr).trans_le (freq_gap hr k)

theorem freq_inv (k : Mode) : 1/freq R k ≤ R := by
  rw [div_le_iff₀ (freq_pos hr _),mul_comm,←div_le_iff₀ hr]
  exact freq_gap hr k

omit hr in
theorem gain_le {a : ℝ} (ha : 0<a) (k : Mode) : gain R a k≤1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg _))

end UV.SlabPhoton.Vacuum

end

/-! The physical reciprocal grid has exactly trivial character on every spatial period. Orthogonality follows by invariance under a change of origin. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ}
def wind (R : ℝ) := repairTorusMomentum (side R) (side R) (side R)

theorem harmonic_cont (R : ℝ) (k : Mode) : Continuous (harmonic R k) := by
  unfold harmonic spatialWave
  fun_prop

theorem harmonic_unit (R : ℝ) (k : Mode) (x : Spatial) : ‖harmonic R k x‖=1 := by
  simp [harmonic,spatialWave,Complex.norm_exp,Complex.mul_re]

theorem harmonic_add (R : ℝ) (k : Mode) (x y : Spatial) :
    harmonic R k (x+y) = harmonic R k x*harmonic R k y := by
  simp only [harmonic,spatialWave,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem harmonic_lip (R : ℝ) (k : Mode) (x y : Spatial) :
    ‖harmonic R k x-harmonic R k y‖≤freq R k * ‖x-y‖ :=
  (spatial_wave_difference _ _ _).trans (min_le_right ..)

variable (hr : 0<R)
include hr
theorem harmonic_period (k : Mode) (n : ℤ × ℤ × ℤ) : harmonic R k (wind R n)=1 := by
  let m := k.val 0*n.1+k.val 1*n.2.1+k.val 2*n.2.2
  have he : ⟪p R k,wind R n⟫=(m:ℝ)*(2*π) := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    simp [wind,repairTorusMomentum,p,orderedTorusMomentum,side,RCLike.inner_apply,m]
    field_simp
    ring
  rw [harmonic,spatialWave,he,Complex.ofReal_mul,Complex.ofReal_intCast]
  push_cast
  rw [mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

theorem harmonic_shift (k : Mode) (x : Spatial) (n : ℤ × ℤ × ℤ) :
    harmonic R k (x+wind R n)=harmonic R k x := by
  rw [harmonic_add,harmonic_period hr,mul_one]

theorem shift_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Spatial → E) (hf : Continuous f)
    (hp : ∀ x n,f (x+wind R n)=f x) (y : Spatial) :
    (∫ x,f (x+y) ∂box R) = ∫ x,f x ∂box R := by
  let L := side R
  have hm : MeasurePreserving (fun x => twoBandCellReduce L L L (x- -y)) (box R) (box R) :=
    twoBand_cell_origin_preserving (side_pos hr) (side_pos hr) (side_pos hr) (-y)
  have he (x : Spatial) : f (twoBandCellReduce L L L (x- -y))=f (x+y) := by
    rw [sub_neg_eq_add]
    exact hp _ _
  simp_rw [←he]
  rw [←integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,hm.map_eq]

theorem p_injective : Function.Injective (p R) := by
  intro j k h
  apply Subtype.ext
  ext i
  have ht := congrArg (fun x : Spatial => x i) h
  have he := mul_left_cancel₀ (one_div_pos.mpr hr).ne'
    (show 1/R * (j.val i:ℝ)=1/R * (k.val i:ℝ) from ht)
  exact_mod_cast he

omit hr in
theorem pair_phase (R : ℝ) (j k : Mode) (x : Spatial) :
    harmonic R j x * conj (harmonic R k x)=spatialWave (p R j-p R k) x := by
  simp only [harmonic,spatialWave,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    ←Complex.exp_add,inner_sub_left,Complex.ofReal_sub]
  congr 1
  ring

theorem separate {j k : Mode} (h : j≠k) :
    ∃ x,harmonic R j x * conj (harmonic R k x)= -1 := by
  let d := p R j-p R k
  have hd : d≠0 := sub_ne_zero.mpr ((p_injective hr).ne h)
  have hn := norm_ne_zero_iff.mpr hd
  refine ⟨(π/‖d‖^2) • d,?_⟩
  have he : ⟪d,(π/‖d‖^2) • d⟫=π := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [pair_phase]
  change Complex.exp (_*(⟪d,_⟫:ℂ))=_
  rw [he,mul_comm,Complex.exp_pi_mul_I]

end UV.SlabPhoton.Vacuum

end

