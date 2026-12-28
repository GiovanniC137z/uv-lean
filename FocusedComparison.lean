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
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import UV.ContinueTwoBandFourierPhysicalPath
import Mathlib.Logic.Equiv.Fin.Rotate
import UV.ContinueTwoBandFourierRawCells
import UV.ContinueOrderedHopTrace
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import UV.ContinueTwoBandSlabPositive
import Mathlib.Topology.Algebra.InfiniteSum.Real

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
  exact @SecondCountableTopology.to_separableSpace _ _
    (TopologicalSpace.Subtype.secondCountableTopology (regular:Set Signal))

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
    simp only [Pi.add_apply]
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
    refine ⟨ae_of_all _ fun s => (hs.shift s).1.const_mul |K s|,?_⟩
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
  rw [← real_inner_self_eq_norm_sq,strip,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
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
    rw [←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by by_cases hs : s∈Ioc u v <;> simp [K,hs]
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
  exact hz.congr (fun t => by rw [neg_one_mul,intervalIntegral.integral_symm,neg_neg])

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

/-! Rectangular Gaussian projections. At each spatial mode and quadrature we keep a finite sum in the continuous orthonormal time basis with its exact white norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Port := Bool × Option (Fin 3)
abbrev Key := Mode × Port × Tone
abbrev Board (s : Finset Mode) (n : Finset Tone) := s × Port × n
abbrev Coords (s : Finset Mode) (n : Finset Tone) := Board s n → ℝ

variable {s : Finset Mode} {n : Finset Tone} (Y : Coords s n)
    (i : s) (j : Port)

def signal (Y : Coords s n) (i : s) (j : Port) : Signal :=
  ∑ h : n, Y (i,j,h) • clockBasis h

def potential (Y : Coords s n) (i : s) (j : Port) (t : ℝ) :=
  ∑ h : n, Y (i,j,h)*sound h t

theorem tone_inner (h l : n) :
    ⟪clockBasis h.val,clockBasis l.val⟫ = if h=l then 1 else 0 := by
  classical
  by_cases he : h=l
  · subst l;rw [if_pos rfl,real_inner_self_eq_norm_sq,clockBasis.orthonormal.1]
    norm_num
  rw [if_neg he]
  exact clockBasis.orthonormal.2 (fun (hh : h.val=l.val) => he (Subtype.ext hh))

theorem white_norm :
    ‖signal Y i j‖^2=∑ h : n,Y (i,j,h)^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,signal,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,tone_inner]
  simp [mul_ite,sq]

theorem channel_cost :
    (∑ d : s, ‖signal Y d j‖^2) ≤ ∑ l,Y l^2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [Fintype.sum_prod_type,white_norm]
  exact Finset.single_le_sum (f:=fun l : Port => ∑ h : n,Y (d,l,h)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem potential_cont : Continuous (potential Y i j) :=
  continuous_finset_sum _ fun _ _ => continuous_const.mul (sound_cont _)

theorem potential_ae : potential Y i j =ᵐ[volume] (signal Y i j) := by
  classical
  let y (h : n) := Y (i,j,h)
  suffices ∀ t : Finset n,(fun u => ∑ h∈t, y h*sound h u) =ᵐ[volume]
      ⇑(∑ h∈t,y h • clockBasis h) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 volume).symm
  | @insert h t ht ih =>
    simp only [Finset.sum_insert ht]
    filter_upwards [Lp.coeFn_add (y h • clockBasis h) (∑ l∈t,y l • clockBasis l),
      Lp.coeFn_smul (y h) (clockBasis h),sound_ae h,ih] with t h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]

theorem potential_budget : Budget volume (potential Y i j) (‖signal Y i j‖^2) := by
  have he : (fun t => potential Y i j t^2) =ᵐ[volume] fun t => signal Y i j t^2 := by
    filter_upwards [potential_ae Y i j] with t ht
    rw [ht]
  exact ⟨(signal_budget _).1.congr he.symm,(integral_congr_ae he).le.trans
    (signal_budget _).2⟩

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
  rw [harmonic,spatialWave,he,Complex.ofReal_mul,Complex.ofReal_intCast]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,mul_comm, mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I m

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

/-! Orthogonality of signed lattice characters with the physical cell measure. The two real quadratures are extracted only after the complex norm estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (hr : 0<R)

theorem box_int (R : ℝ) {E : Type} [NormedAddCommGroup E] {f : Spatial → E} (hf : Continuous f) :
    Integrable f (box R) := by
  have h : cube R ⊆ Metric.closedBall (0:Spatial) (side R+side R+side R) :=
    fun _ hx => by simpa using twoBand_torus_cell_norm hx
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set h

include hr
theorem pair_integral (j k : Mode) :
    (∫ x,harmonic R j x * conj (harmonic R k x) ∂box R) =
      if j=k then (vol R:ℂ) else 0 := by
  by_cases h : j=k
  · subst k
    simp [Complex.mul_conj',harmonic_unit,integral_const,vol,Complex.real_smul]
  rw [if_neg h]
  let f x := harmonic R j x * conj (harmonic R k x)
  have hf : Continuous f := (harmonic_cont ..).mul (harmonic_cont ..).star
  have hp (x n) : f (x+wind R n)=f x := by simp only [f,harmonic_shift hr]
  obtain ⟨y,hy⟩ := separate hr h
  have he (x) : f (x+y)= -f x := by
    simp only [f,harmonic_add,map_mul]
    linear_combination (harmonic R j x * conj (harmonic R k x))*hy
  have hh := shift_integral hr f hf hp y
  simp_rw [he] at hh
  rw [integral_neg] at hh
  have h0 : (2:ℂ)*(∫ x,f x ∂box R)=0 := by linear_combination -hh
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

variable {I : Type} [Fintype I] (k : I → Mode) (hk : Function.Injective k)

def fourierSum (R : ℝ) (k : I → Mode) (b : I → ℂ) (x : Spatial) :=
  ∑ i,harmonic R (k i) x*b i

omit hr in
theorem fourier_cont (R : ℝ) (b : I → ℂ) : Continuous (fourierSum R k b) :=
  continuous_finset_sum _ fun _ _ => (harmonic_cont ..).mul continuous_const

omit hr in
theorem fourier_sq (R : ℝ) (b : I → ℂ) (x : Spatial) :
    ((‖fourierSum R k b x‖^2:ℝ):ℂ) =
      ∑ i,∑ j,harmonic R (k i) x * conj (harmonic R (k j) x)*(b i*conj (b j)) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj',fourierSum,map_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intros
  ring

include hk
theorem parseval (b : I → ℂ) :
    (∫ x,‖fourierSum R k b x‖^2 ∂box R) = vol R * ∑ i,‖b i‖^2 := by
  classical
  let f (i j : I) (x : Spatial) :=
    harmonic R (k i) x * conj (harmonic R (k j) x)*(b i*conj (b j))
  have hi (i j) : Integrable (f i j) (box R) :=
    box_int R (((harmonic_cont ..).mul (harmonic_cont ..).star).mul continuous_const)
  have hj (i) : Integrable (fun x => ∑ j,f i j x) (box R) :=
    integrable_finset_sum _ fun j _ => hi i j
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  simp_rw [fourier_sq]
  rw [integral_finset_sum _ fun i _ => hj i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ fun j _ => hi i j]
  simp only [f,integral_mul_const,pair_integral hr,hk.eq_iff]
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl,Complex.mul_conj',Complex.ofReal_pow]
  · intro j _ h
    rw [if_neg (Ne.symm h),zero_mul]
  · simp

end UV.SlabPhoton.Vacuum

end

/-! Spatial synthesis with both signed modes and a chosen real quadrature. Orthogonality is applied to the complex sum before taking the measured real component. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


def part (r : Bool) : ℂ →L[ℝ] ℝ := if r then Complex.reCLM else Complex.imCLM

theorem part_le (r : Bool) (z : ℂ) : |part r z| ≤ ‖z‖ := by
  cases r
  · exact Complex.abs_im_le_norm z
  exact Complex.abs_re_le_norm z

variable {R : ℝ} {I : Type} [Fintype I] (k : I → Mode)
    (r : Bool) (b : I → ℂ) (f : I → ℝ → ℝ)

def coeff (b : I → ℂ) (f : I → ℝ → ℝ) (t : ℝ) (i : I) := b i*(f i t:ℂ)
def synth (R : ℝ) (k : I → Mode) (r : Bool) (b : I → ℂ) (f : I → ℝ → ℝ)
    (z : TwoBandPoint) :=
  unitMass R * part r (fourierSum R k (coeff b f z.1) z.2)

theorem synth_sum (R : ℝ) (z : TwoBandPoint) :
    synth R k r b f z =
      unitMass R * ∑ i,f i z.1 * part r (harmonic R (k i) z.2*b i) := by
  simp only [synth,fourierSum,map_sum,coeff,←mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,←Complex.real_smul,map_smul,smul_eq_mul]

def density (R : ℝ) (k : I → Mode) (b : I → ℂ) (f : I → ℝ → ℝ) (z : TwoBandPoint) :=
  unitMass R^2 * ‖fourierSum R k (coeff b f z.1) z.2‖^2

theorem below_density (R : ℝ) (z : TwoBandPoint) :
    ‖synth R k r b f z ^2‖ ≤ density R k b f z := by
  rw [Real.norm_of_nonneg (sq_nonneg _),synth,mul_pow,density]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (part_le ..) _

variable (hr : 0<R) (hk : Function.Injective k)
include hr hk
theorem integrated_density (t : ℝ) :
    (∫ x,density R k b f (t,x) ∂box R)=∑ i,‖b i‖^2*f i t^2 := by
  simp only [density,integral_const_mul,parseval hr k hk,←mul_assoc,normalize hr,one_mul,
    coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

omit hr hk in
theorem continuous_fourier (R : ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z : TwoBandPoint => fourierSum R k (coeff b f z.1) z.2) := by
  unfold fourierSum coeff
  have hp (i) := harmonic_cont R (k i)
  fun_prop

theorem synth_budget (hf : ∀ i,Continuous (f i)) {B : I → ℝ}
    (hb : ∀ i,Budget volume (f i) (B i)) :
    Budget (full R) (synth R k r b f) (∑ i,‖b i‖^2*B i) := by
  have hc := continuous_fourier k b f R hf
  have hd : Continuous (density R k b f) := continuous_const.mul (hc.norm.pow 2)
  have hp (i) : Integrable (fun t => ‖b i‖^2*f i t^2) :=
    (hb i).1.const_mul _
  have hi : Integrable (density R k b f) (full R) := by
    apply (integrable_prod_iff hd.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => box_int R
      (hd.comp (continuous_const.prodMk continuous_id)),?_⟩
    have hn (z) : ‖density R k b f z‖=density R k b f z :=
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [hn,integrated_density k b f hr hk]
    exact integrable_finset_sum _ fun i _ => hp i
  have hh : Continuous (synth R k r b f) :=
    continuous_const.mul ((part r).continuous.comp hc)
  have hl := hi.mono' (hh.pow 2).aestronglyMeasurable
    (ae_of_all _ (below_density k r b f R))
  refine ⟨hl, (integral_mono hl hi (fun z => (le_abs_self _).trans
    (below_density k r b f R z))).trans ?_⟩
  rw [full,integral_prod _ hi]
  simp_rw [integrated_density k b f hr hk]
  rw [integral_finset_sum _ fun i _ => hp i]
  exact Finset.sum_le_sum fun i _ => by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hb i).2 (sq_nonneg _)

end UV.SlabPhoton.Vacuum

end

/-! Squared bounds for a finite collection of channels or legs. The only combinatorial losses in this estimate are polynomial. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {X I : Type} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    {F : I → X → ℝ} {B : ℝ}

theorem sum_square (f : I → ℝ) :
    (∑ i,f i)^2 ≤ (Fintype.card I:ℝ) * ∑ i,f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) (fun _ => (1:ℝ)) f

theorem budget_total (hm : ∀ i,Measurable (F i)) (hb : ∀ i,Budget μ (F i) B) :
    Budget μ (fun x => ∑ i,F i x) ((Fintype.card I:ℝ)^2 * B) := by
  let n : ℝ := Fintype.card I
  have hn : 0≤n := by unfold n;positivity
  have hi : Integrable (fun x => ∑ i,F i x^2) μ :=
    integrable_finset_sum _ fun i _ => (hb i).1
  have he (x) : ‖(∑ i,F i x)^2‖ ≤ n * ∑ i,F i x^2 :=
    (Real.norm_of_nonneg (sq_nonneg _)).le.trans (sum_square (fun i => F i x))
  have hs := (hi.const_mul n).mono'
    ((Finset.measurable_sum _ fun i _ => hm i).pow_const 2).aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hs,(integral_mono hs (hi.const_mul _) (fun x => (le_abs_self _).trans (he x))).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => (hb i).1),sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hn
  exact (Finset.sum_le_sum (fun i _ => (hb i).2)).trans_eq (by simp)

theorem Budget.sub {f g : X → ℝ} {a b : ℝ} (h : Budget μ f a) (k : Budget μ g b)
    (hf : Measurable f) (hg : Measurable g) :
    Budget μ (fun x => f x-g x) (2*(a+b)) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,neg_one_sq,one_mul] using
    h.add (k.scale (-1)) hf (measurable_const.mul hg)

end UV.SlabPhoton.Vacuum

end

/-! The three physical unit axes are projected perpendicular to each nonzero lattice momentum. The scalar channel is independent and has the zero-mean Gauss multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


open Submodule
open scoped NNReal

def axis (l : Fin 3) : UnitVector Spatial :=
  ⟨EuclideanSpace.single l 1,by simp⟩
def projection (R : ℝ) (k : Mode) : Spatial →L[ℝ] Spatial :=
  (ℝ ∙ p R k)ᗮ.starProjection
def polarization (R : ℝ) (k : Mode) (l : Fin 3) := projection R k (axis l).val
def beam (R a : ℝ) (k : Mode) (l : Fin 3) : Spatial →L[ℝ] ℝ :=
  gain R a k • innerSL ℝ (polarization R k l)

theorem projected (R : ℝ) (k : Mode) (l : Fin 3) :
    ⟪p R k,polarization R k l⟫=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (Submodule.starProjection_apply_mem _ _)

theorem polarization_norm (R : ℝ) (k : Mode) (l : Fin 3) :
    ‖polarization R k l‖ ≤ 1 :=
  ((projection R k).le_opNorm (axis l).val).trans (by
    rw [(axis l).property,mul_one]
    exact (ℝ ∙ p R k)ᗮ.starProjection_norm_le)

theorem beam_le {a : ℝ} (ha : 0<a) (R : ℝ) (k : Mode) (l : Fin 3) (z : Spatial) :
    |beam R a k l z| ≤ ‖z‖ := by
  simp only [beam,ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,abs_mul]
  rw [abs_of_pos (show 0<gain R a k from exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gain_le ha k)).trans
    ((abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) (polarization_norm ..)))

abbrev Ray := Bool × Fin 3
def ray (d : Ray) : Port := (d.1,some d.2)
def scalar (r : Bool) : Port := (r,none)

variable {s : Finset Mode} {n : Finset Tone} {R : ℝ}
    (hr : 0<R) (a : ℝ) (Y : Coords s n)

def scalarLine (R a : ℝ) (Y : Coords s n) (r : Bool) (y : TwoBandPoint) :=
  unitMass R * ∑ i : s,potential Y i (scalar r) y.1 *
    part r (harmonic R i y.2*(gain R a i /freq R i:ℝ))

def vectorLine (hr : 0<R) (a : ℝ) (Y : Coords s n) (d : Ray) (y : TwoBandPoint) :
    Spatial →L[ℝ] ℝ :=
  unitMass R • ∑ i : s,
    (response (freq_pos hr i) (signal Y i (ray d)) y.1 *
      part d.1 (harmonic R i y.2)) • beam R a i d.2

def φ (R a : ℝ) (Y : Coords s n) (y : TwoBandPoint) := ∑ r,scalarLine R a Y r y
def A (hr : 0<R) (a : ℝ) (Y : Coords s n) (y : TwoBandPoint) := ∑ d,vectorLine hr a Y d y

theorem scalar_cont (R : ℝ) (r : Bool) : Continuous (scalarLine R a Y r) := by
  unfold scalarLine
  have hp (i) := potential_cont Y i (scalar r)
  have ht (i) := harmonic_cont R i
  fun_prop

theorem vector_cont (d : Ray) : Continuous (vectorLine hr a Y d) := by
  unfold vectorLine
  have hp (i) := response_cont (freq_pos hr (i:s)) (signal Y i (ray d))
  have ht (i) := harmonic_cont R i
  fun_prop

theorem φ_cont (R : ℝ) : Continuous (φ R a Y) :=
  continuous_finset_sum _ fun r _ => scalar_cont a Y R r
theorem A_cont : Continuous (A hr a Y) :=
  continuous_finset_sum _ fun d _ => vector_cont hr a Y d

theorem A_period (t : ℝ) (m : ℤ × ℤ × ℤ) (x : Spatial) :
    A hr a Y (t,x+wind R m)=A hr a Y (t,x) := by
  simp only [A,vectorLine,harmonic_shift hr]

include hr in
theorem φ_period (t : ℝ) (m : ℤ × ℤ × ℤ) (x : Spatial) :
    φ R a Y (t,x+wind R m)=φ R a Y (t,x) := by
  simp only [φ,scalarLine,harmonic_shift hr]

end UV.SlabPhoton.Vacuum

end

/-! Slab inputs and their basepoint estimates. The transverse field is tested on the actual spatial displacement. The scalar variation is integrated along a signed temporal segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal

def vertical (B : TwoBandPoint → ℝ) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :=
  ∫ t in z.1+u..z.1+v,B (t,z.2+y)

theorem vertical_cont {B : TwoBandPoint → ℝ} (hB : Continuous B) (u v : ℝ)
    (y : Spatial) : Continuous (vertical B u v y) := by
  have he (z : TwoBandPoint) : vertical B u v y z =
      (∫ t in u..v,B (z.1+t,z.2+y)) :=
    (intervalIntegral.integral_comp_add_left (fun t => B (t,z.2+y)) z.1).symm
  rw [funext he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry]
  fun_prop

abbrev Form := Spatial →L[ℝ] ℝ
structure Background (R : ℝ) where
  field : TwoBandPoint → Form
  scalarPart : TwoBandPoint → ℝ
  cf : Continuous field
  cs : Continuous scalarPart
  pf : ∀ t x k,field (t,x+wind R k)=field (t,x)
  ps : ∀ t x k,scalarPart (t,x+wind R k)=scalarPart (t,x)

variable {R : ℝ}
def travel (B : Background R) (w y : Spatial) (t : ℝ) (z : TwoBandPoint) :=
  B.field (z.1+t,z.2+y) w - B.field z w

def drift (B : Background R) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :=
  vertical B.scalarPart u v y z - vertical B.scalarPart u v 0 z

theorem drift_cont (B : Background R) (u v : ℝ) (y : Spatial) :
    Continuous (drift B u v y) :=
  (vertical_cont B.cs u v y).sub (vertical_cont B.cs u v 0)

theorem travel_cont (B : Background R) (w y : Spatial) (t : ℝ) :
    Continuous (travel B w y t) := by
  have h := B.cf
  unfold travel
  fun_prop

structure Control (B : Background R) (U : ℝ) : Prop where
  nn : 0≤U
  base : ∀ w, Budget (full R) (fun z => B.field z w) (36*((‖w‖*R)^2*U))
  move : ∀ w y t, Budget (full R) (travel B w y t)
    (360*((‖w‖*(|t|+‖y‖))^2*U))
  time : ∀ u v y, Budget (full R) (drift B u v y) (4*((‖y‖*|v-u|)^2*U))

end UV.SlabPhoton.Vacuum

end

/-! In the projected field every slot is priced in the same whitened free norm. Spatial differences cancel the Gauss singularity even in the instantaneous channel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ}
    (hr : 0<R) (ha : 0<a) (Y : Coords s n)
def total (Y : Coords s n) := ∑ l,Y l^2
theorem total_nn : 0≤total Y := Finset.sum_nonneg fun _ _ => sq_nonneg _

include hr in
theorem channel (j : Port) (b : s → ℂ) (f : s → ℝ → ℝ) (d : s → ℝ) (M : ℝ)
    (hf : ∀ i,Continuous (f i))
    (hb : ∀ i,Budget volume (f i) ((d i)^2*‖signal Y i j‖^2))
    (hd : ∀ i,‖b i‖*|d i| ≤ M) :
    Budget (full R) (synth R (fun i : s => i.val) j.1 b f) (M^2*total Y) := by
  have hc := synth_budget (fun i : s => i.val) j.1 b f hr Subtype.val_injective hf hb
  apply hc.weaken
  apply le_trans _ (mul_le_mul_of_nonneg_left (channel_cost Y j) (sq_nonneg M))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←mul_assoc,←sq_abs (d i),←mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hd i) _) (sq_nonneg _)


end UV.SlabPhoton.Vacuum

end

/-! Separate the two effects of a basepoint translation on the projected field. The amplitude and the momentum of a transverse mode enter different estimates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R : ℝ}
   (hr : 0<R) (a : ℝ) (Y : Coords s n) (d : Ray) (w y : Spatial) (u : ℝ)

def phase (R a : ℝ) (d : Ray) (w y : Spatial) (k : Mode) :=
  harmonic R k y * (beam R a k d.2 w:ℂ)

def timed (hr : 0<R) (Y : Coords s n) (d : Ray) (u : ℝ) (i : s) (t : ℝ) :=
  response (freq_pos hr i) (signal Y i (ray d)) (t+u)

def spot (hr : 0<R) (a : ℝ) (Y : Coords s n) (d : Ray) (w y : Spatial) (u : ℝ)
    (z : TwoBandPoint) := vectorLine hr a Y d (z.1+u,z.2+y) w

theorem spot_cont : Continuous (spot hr a Y d w y u) :=
  ((vector_cont hr a Y d).comp ((continuous_fst.add continuous_const).prodMk
    (continuous_snd.add continuous_const))).clm_apply continuous_const

theorem timed_cont (i : s) : Continuous (timed hr Y d u i) :=
  (response_cont _ _).comp (continuous_id.add continuous_const)

theorem spot_sum (z : TwoBandPoint) :
    spot hr a Y d w y u z =
    unitMass R * ∑ i : s,timed hr Y d u i z.1 * part d.1 (harmonic R i z.2*phase R a d w y i) := by
  simp only [spot,vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul,timed,harmonic_add,phase,←mul_assoc]
  apply congrArg (unitMass R * ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (harmonic R _ _ * _),←Complex.real_smul,map_smul,smul_eq_mul]
  ring

theorem spot_eq (z : TwoBandPoint) :
    synth R (fun i : s => i.val) d.1 (fun i => phase R a d w y i) (timed hr Y d u) z =
    spot hr a Y d w y u z := by
  rw [synth_sum,spot_sum]

theorem shift_clock (z : TwoBandPoint) :
    synth R (fun i : s => i.val) d.1 (fun i => phase R a d w y i)
      (fun i t => timed hr Y d u i t-timed hr Y d 0 i t) z =
    spot hr a Y d w y u z - spot hr a Y d w y 0 z := by
  rw [synth_sum,spot_sum,spot_sum,←mul_sub,←Finset.sum_sub_distrib]
  simp only [sub_mul]

theorem shift_location (z : TwoBandPoint) :
    synth R (fun i : s => i.val) d.1
      (fun i => phase R a d w y i-phase R a d w 0 i) (timed hr Y d 0) z =
    spot hr a Y d w y 0 z - spot hr a Y d w 0 0 z := by
  rw [synth_sum,spot_sum,spot_sum,←mul_sub,←Finset.sum_sub_distrib]
  simp only [mul_sub,map_sub]

end UV.SlabPhoton.Vacuum

end

/-! Control of a real transverse readout on the full basepoint domain. The constant does not depend on the slab endpoints or on the retained modes. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ} (hr : 0<R) (ha : 0<a)
  (Y : Coords s n) (d : Ray) (w y : Spatial) (u : ℝ)

theorem timed_size (i : s) :
    Budget volume (timed hr Y d u i)
      ((1/freq R i)^2 * ‖signal Y i (ray d)‖^2) :=
  (response_size (freq_pos hr i) (signal Y i (ray d))).shift u

include ha
theorem phase_le (R : ℝ) (k : Mode) : ‖phase R a d w y k‖ ≤ ‖w‖ := by
  rw [phase,norm_mul,harmonic_unit,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact beam_le ha _ _ _ _

include hr
theorem phase_move (k : Mode) :
    ‖phase R a d w y k - phase R a d w 0 k‖ * |1/freq R k| ≤ ‖w‖*‖y‖ := by
  have hp := freq_pos hr k
  have h := harmonic_lip R k y 0
  rw [sub_zero] at h
  rw [phase,phase,←sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hp)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h (beam_le ha _ _ _ _)
    (abs_nonneg _) (by positivity)) (one_div_pos.mpr hp).le)
  exact le_of_eq (by field_simp)

theorem baseline :
    Budget (full R) (spot hr a Y d w 0 0) ((‖w‖*R)^2*total Y) := by
  refine (channel hr Y (ray d) (fun i => phase R a d w 0 i) (timed hr Y d 0)
    (fun i => 1/freq R i) (‖w‖*R) (timed_cont hr Y d 0) (timed_size hr Y d 0) ?_).congr
      (spot_eq hr a Y d w 0 0)
  intro i
  rw [abs_of_pos (one_div_pos.mpr (freq_pos hr _))]
  exact mul_le_mul (phase_le ha d w 0 _ i) (freq_inv hr i) (one_div_pos.mpr (freq_pos hr _)).le
    (norm_nonneg _)

theorem moved_time :
    Budget (full R) (fun z => spot hr a Y d w y u z-spot hr a Y d w y 0 z)
      ((‖w‖*(2*|u|))^2*total Y) := by
  refine (channel hr Y (ray d) (fun i => phase R a d w y i)
    (fun i t => timed hr Y d u i t-timed hr Y d 0 i t)
    (fun _ => 2*|u|) (‖w‖*(2*|u|))
    (fun i => (timed_cont hr Y d u i).sub (timed_cont hr Y d 0 i)) ?_ ?_).congr
      (shift_clock hr a Y d w y u)
  · intro i
    simpa only [sub_zero] using response_move (freq_pos hr i) (signal Y i (ray d)) u 0
  intro i
  rw [abs_of_nonneg (show 0≤2*|u| by positivity)]
  exact mul_le_mul_of_nonneg_right (phase_le ha d w y R i) (by positivity)

theorem moved_space :
    Budget (full R) (fun z => spot hr a Y d w y 0 z-spot hr a Y d w 0 0 z)
      ((‖w‖*‖y‖)^2*total Y) :=
  (channel hr Y (ray d) (fun i => phase R a d w y i-phase R a d w 0 i) (timed hr Y d 0)
    (fun i => 1/freq R i) (‖w‖*‖y‖) (timed_cont hr Y d 0) (timed_size hr Y d 0)
    (fun i => phase_move hr ha d w y i)).congr (shift_location hr a Y d w y)

theorem movement :
    Budget (full R) (fun z => spot hr a Y d w y u z-spot hr a Y d w 0 0 z)
      (2*((‖w‖*(2*|u|))^2*total Y+(‖w‖*‖y‖)^2*total Y)) := by
  have hp := (spot_cont hr a Y d w y 0).measurable
  exact ((moved_time hr ha Y d w y u).add (moved_space hr ha Y d w y)
    ((spot_cont ..).measurable.sub hp) (hp.sub (spot_cont ..).measurable)).congr
      (fun _ => sub_add_sub_cancel ..)

end UV.SlabPhoton.Vacuum

end

/-! Each vertical leg loses its spatially constant part at its own actual times. The interval norm and a single spatial difference pay for the entire Gauss multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ}
    (hr : 0<R) (ha : 0<a) (Y : Coords s n)
    (u v : ℝ) (y : Spatial) (r : Bool)
def impulse (Y : Coords s n) (r : Bool) (u v : ℝ) (i : s) (t : ℝ) :=
  ∫ w in (t+u)..(t+v),potential Y i (scalar r) w

theorem impulse_cont (i : s) : Continuous (impulse Y r u v i) := by
  have hh := potential_cont Y i (scalar r)
  unfold impulse
  simp_rw [fun t => primitive_move (t+u) (t+v) hh]
  exact ((primitive_cont hh).comp (continuous_id.add continuous_const)).sub
    ((primitive_cont hh).comp (continuous_id.add continuous_const))

def coulomb (R a : ℝ) (y : Spatial) (k : Mode) :=
  (harmonic R k y-harmonic R k 0)*(gain R a k/freq R k:ℝ)

theorem integrate_scalar (R a : ℝ) (z : TwoBandPoint) :
    vertical (scalarLine R a Y r) u v y z =
      unitMass R * ∑ i : s,impulse Y r u v i z.1 *
        part r (harmonic R i (z.2+y)*(gain R a i/freq R i:ℝ)) := by
  simp only [vertical,scalarLine,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [impulse,intervalIntegral.integral_mul_const]
  intro i _
  exact ((potential_cont Y i (scalar r)).mul continuous_const).intervalIntegrable ..

theorem spatial_subtraction (R a : ℝ) (z : TwoBandPoint) :
    synth R (fun i : s => i.val) r (fun i => coulomb R a y i) (impulse Y r u v) z =
      vertical (scalarLine R a Y r) u v y z - vertical (scalarLine R a Y r) u v 0 z := by
  rw [synth_sum,integrate_scalar,integrate_scalar,←mul_sub,←Finset.sum_sub_distrib]
  apply congrArg (unitMass R * ·)
  apply Finset.sum_congr rfl
  intro i _
  simp only [coulomb,←mul_assoc,mul_sub,sub_mul,map_sub,harmonic_add]

include hr ha
theorem coulomb_le (k : Mode) : ‖coulomb R a y k‖ ≤ ‖y‖ := by
  have hk := freq_pos hr k
  have hv := harmonic_lip R k y 0
  rw [sub_zero] at hv
  rw [coulomb,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos (show 0<gain R a k from exp_pos _) hk)]
  apply le_trans (mul_le_mul hv (div_le_div_of_nonneg_right (gain_le ha k) hk.le)
    (div_pos (show 0<gain R a k from exp_pos _) hk).le (by positivity))
  exact le_of_eq (by field_simp)

theorem vertical_mode :
    Budget (full R) (fun z => vertical (scalarLine R a Y r) u v y z -
      vertical (scalarLine R a Y r) u v 0 z)
      ((‖y‖*|v-u|)^2*total Y) := by
  refine (channel hr Y (scalar r) (fun i => coulomb R a y i) (impulse Y r u v)
    (fun _ => v-u) (‖y‖*|v-u|) (impulse_cont Y u v r)
    (fun i => gate_size u v (potential_cont ..) (potential_budget Y i (scalar r)))
    (fun i => mul_le_mul_of_nonneg_right (coulomb_le hr ha y i) (abs_nonneg _))).congr ?_
  exact spatial_subtraction Y u v y r R a

end UV.SlabPhoton.Vacuum

end

/-! The same two bounds hold on the full physical readout after summing the six transverse and two scalar channels. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R a : ℝ} (hr : 0<R) (ha : 0<a)
  (Y : Coords s n)

def fields (hr : 0<R) (a : ℝ) (Y : Coords s n) : Background R where
  field := A hr a Y
  scalarPart := φ R a Y
  cf := A_cont hr a Y
  cs := φ_cont a Y R
  pf t x k := A_period hr a Y t k x
  ps t x k := φ_period hr a Y t k x

theorem assemble (a : ℝ) (w y : Spatial) (u : ℝ) (z : TwoBandPoint) :
    (∑ d,spot hr a Y d w y u z)=(fields hr a Y).field (z.1+u,z.2+y) w := by
  simp only [fields,A,ContinuousLinearMap.sum_apply,spot]

theorem combine_scalar (a : ℝ) (u v : ℝ) (y : Spatial) (z : TwoBandPoint) :
    (∑ r,vertical (scalarLine R a Y r) u v y z)=vertical (φ R a Y) u v y z := by
  simp only [φ,vertical]
  rw [intervalIntegral.integral_finset_sum]
  intro r _
  exact ((scalar_cont a Y R r).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..

include ha
theorem physical_control : Control (fields hr a Y) (total Y) := by
  have hd (d w y u) := (spot_cont hr a Y d w y u).measurable
  have hc : (Fintype.card Ray:ℝ)^2=36 := by norm_num [Ray]
  refine ⟨total_nn Y,fun w => ?_,fun w y u => ?_,fun u v y => ?_⟩
  · have h := budget_total (fun d => hd d w 0 0) (fun d => baseline hr ha Y d w)
    rw [hc] at h
    exact h.congr (fun z => by rw [assemble];simp)
  · have h := budget_total
      (fun d => (hd d w y u).sub (hd d w 0 0)) (fun d => movement hr ha Y d w y u)
    rw [hc] at h
    have hu := total_nn Y
    apply Budget.weaken (h.congr (g:=travel (fields hr a Y) w y u) (fun z => ?_))
    · have hl : 0≤‖w‖^2*|u| *‖y‖*total Y := by positivity
      nlinarith only [hl,show 0≤‖w‖^2*|u|^2*total Y by positivity,
        show 0≤‖w‖^2*‖y‖^2*total Y by positivity]
    simp only [Finset.sum_sub_distrib,assemble,travel,add_zero,Prod.mk.eta]
  have hm (r a') := (vertical_cont (scalar_cont a Y R r) u v a').measurable
  have h := budget_total (fun r => (hm r y).sub (hm r 0)) (vertical_mode hr ha Y u v y)
  rw [show (Fintype.card Bool:ℝ)^2=4 by norm_num] at h
  exact h.congr fun z => by
    rw [Finset.sum_sub_distrib,combine_scalar,combine_scalar]
    rfl

end UV.SlabPhoton.Vacuum

end

/-! The lifted ordered polygon on the carrier chart of the fixed sector plane. Its time coordinate closes. Its spatial coordinate can accumulate any integer winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Step := OrderedHopStep
abbrev Walk (n : ℕ) := Fin n → Step
abbrev Wind := OrderedHopWinding
def lift (R : ℝ) (w : Wind) : Step := (0,orderedHopLattice (side R) w)

variable {n : ℕ} {R : ℝ}

def entry (D : Walk n) (i : ℕ) : Step := if h : i<n then D ⟨i,h⟩ else 0
def origin (D : Walk n) (j : ℕ) := ∑ i ∈ Finset.range j,entry D i
def length (D : Walk n) := ∑ i,orderedHopLength (D i)
def size (D : Walk n) := 1+length D
def closed (R : ℝ) (w : Wind) (D : Walk n) := ∑ j,D j=lift R w

variable (D : Walk n)

theorem entry_at (i : Fin n) : entry D i.val = D i := by simp [entry,i.isLt]
theorem origin_zero : origin D 0=0 := by simp [origin]
theorem origin_succ (j : Fin n) : origin D (j.val+1)=origin D j.val + D j := by
  rw [origin,Finset.sum_range_succ,entry_at];rfl
theorem origin_end : origin D n = ∑ j,D j := by
  simp only [origin,←Fin.sum_univ_eq_sum_range,entry_at]
theorem origin_cont (j : ℕ) : Continuous (fun X : Walk n => origin X j) := by
  refine continuous_finset_sum _ fun i _ => ?_
  by_cases h : i<n
  · simp only [entry,dif_pos h];exact continuous_apply _
  simp only [entry,dif_neg h];exact continuous_const

theorem length_nn : 0≤length D := Finset.sum_nonneg fun _ _ => orderedHop_length_nonneg _
theorem size_nn : 0≤size D := add_nonneg zero_le_one (length_nn _)

theorem step_size (j : Fin n) : orderedHopLength (D j)≤size D :=
  (Finset.single_le_sum (f:=fun i => orderedHopLength (D i))
    (fun _ _ => orderedHop_length_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem component_small {ι : Type} (s : Finset ι) (f : ι → Step) :
    orderedHopLength (∑ i∈s,f i) ≤ ∑ i∈s,orderedHopLength (f i) := by
  simp only [orderedHopLength,Prod.fst_sum,Prod.snd_sum,Finset.sum_add_distrib]
  exact add_le_add (Finset.abs_sum_le_sum_abs ..) (norm_sum_le ..)

theorem origin_size (j : ℕ) (h : j≤n) : orderedHopLength (origin D j) ≤ size D := by
  apply (component_small (Finset.range j) (entry D)).trans
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => orderedHopLength (entry D i))
    (Finset.range_mono h) (fun i _ _ => orderedHop_length_nonneg _)
  apply hs.trans
  simp only [←Fin.sum_univ_eq_sum_range,entry_at,size,length]
  exact le_add_of_nonneg_left zero_le_one

theorem winding_small (hr : 0<R) {w : Wind} (hc : closed R w D) (hw : w≠0) :
    R≤size D := by
  have hs : R≤side R := by unfold side;nlinarith [Real.pi_gt_three]
  apply hs.trans
  apply (orderedHop_lattice_gap (side_pos hr).le hw).trans
  have he := component_small Finset.univ D
  rw [show ∑ j,D j=lift R w from hc] at he
  simp only [orderedHopLength,lift,abs_zero,zero_add] at he
  exact he.trans (le_add_of_nonneg_left zero_le_one)

end UV.SlabPhoton.Vacuum

end

/-! An integrated estimate for the whole straight segment on the infinite carrier-time line. Tonelli's direction is chosen so that the finite bound precedes the interchange. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


def bar := (volume : Measure ℝ).restrict (Ioc 0 1)
instance : IsProbabilityMeasure bar := by
  constructor
  simp [bar,Real.volume_Ioc]

theorem bar_one : bar.real univ=1 := by simp [measureReal_def]

theorem in_bar : ∀ᵐ t ∂bar,t∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem mean_square {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0:ℝ)..1,f t)^2≤∫ t,f t^2 ∂bar := by
  have hi : Integrable (fun t => f t^2) bar :=
    ((hf.pow 2).intervalIntegrable 0 1).1
  have h := weighted (k:=fun _ => 1) (f:=f) (μ:=bar) (integrable_const _)
    (by simpa only [abs_one,one_mul] using hi)
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [abs_one,one_mul,integral_const,bar_one,one_smul] using h

theorem smooth_average {R B : ℝ} (f : TwoBandPoint → ℝ → ℝ)
    (hc : Continuous (Function.uncurry f))
    (hb : ∀ t ∈ Ioc (0:ℝ) 1,Budget (full R) (fun z => f z t) B) :
    Budget (full R) (fun z => ∫ t in (0:ℝ)..1,f z t) B := by
  have hm : Continuous (fun z => ∫ t in (0:ℝ)..1,f z t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  have hi : Integrable (Function.uncurry fun z t => f z t^2) ((full R).prod bar) := by
    apply (integrable_prod_iff' (hc.pow 2).aestronglyMeasurable).mpr
    refine ⟨(in_bar).mono (fun t ht => (hb t ht).1),?_⟩
    apply (integrable_const B).mono'
      ((hc.pow 2).norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable)
    filter_upwards [in_bar] with t ht
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (sq_nonneg (_:ℝ))]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact (hb t ht).2
  have h (z) : (∫ t in (0:ℝ)..1,f z t)^2 ≤ ∫ t,f z t^2 ∂bar :=
    mean_square (hc.comp (continuous_const.prodMk continuous_id))
  have hj := hi.integral_prod_left.mono' (hm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (h z))
  refine ⟨hj,(integral_mono hj hi.integral_prod_left h).trans ?_⟩
  change (∫ z,∫ t,f z t^2 ∂bar ∂full R)≤B
  rw [integral_integral_swap hi]
  apply (integral_mono_ae hi.integral_prod_right (integrable_const B)
    ((in_bar).mono (fun t ht => (hb t ht).2))).trans
  rw [integral_const,bar_one,one_smul]

end UV.SlabPhoton.Vacuum

end

/-! Whole lifted segment with the value at the common basepoint removed. The estimate includes the displacement to the beginning of the segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R U : ℝ} {B : Background R} {n : ℕ}
  (hB : Control B U) (D : Walk n) (j : Fin n)

def beginStep (D : Walk n) (j : Fin n) := origin D j.val
def endStep (D : Walk n) (j : Fin n) := origin D (j.val+1)
def segment (D : Walk n) (j : Fin n) (r : ℝ) :=
  (beginStep D j).2 + r • (D j).2

def residual (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  ∫ r in (0:ℝ)..1,travel B (D j).2 (segment D j r) (endStep D j).1 z

def changeAt (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  drift B (beginStep D j).1 (endStep D j).1 (beginStep D j).2 z + residual B D j z

theorem step_length :
    |(D j).1| ≤ size D ∧ ‖(D j).2‖ ≤ size D := by
  have h := step_size D j
  unfold orderedHopLength at h
  constructor <;> linarith [norm_nonneg (D j).2,abs_nonneg (D j).1]

theorem before_length : ‖(beginStep D j).2‖ ≤ size D :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (origin_size D j.val j.isLt.le)

theorem after_length : |(endStep D j).1| ≤ size D :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (origin_size D (j.val+1) j.isLt)

theorem segment_length {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    |(endStep D j).1| + ‖segment D j r‖ ≤ 3*size D := by
  have h : ‖r • (D j).2‖ ≤ size D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (step_length D j).2
  unfold segment
  linarith [after_length D j,before_length D j,norm_add_le (beginStep D j).2 (r • (D j).2)]

theorem along_cont (B : Background R) :
    Continuous (Function.uncurry fun z r =>
      travel B (D j).2 (segment D j r) (endStep D j).1 z) := by
  have hc := B.cf
  dsimp [Function.uncurry,travel,segment]
  fun_prop

theorem residual_cont (B : Background R) : Continuous (residual B D j) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (along_cont D j B) _ _

theorem change_cont (B : Background R) : Continuous (changeAt B D j) :=
  (drift_cont ..).add (residual_cont ..)

include hB
theorem residual_price :
    Budget (full R) (residual B D j) (3240*(size D ^4*U)) := by
  refine smooth_average _ (along_cont D j B) ?_
  intro r hr
  refine (hB.move ..).weaken ?_
  have hx := mul_le_mul (step_length D j).2 (segment_length D j hr)
    (by positivity) (size_nn D)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) hB.nn) (by norm_num : (0:ℝ)≤360))
  exact le_of_eq (by ring)

theorem change_price :
    Budget (full R) (changeAt B D j) (6488*(size D ^4*U)) := by
  have hv := hB.time (beginStep D j).1 (endStep D j).1 (beginStep D j).2
  have ht : |(endStep D j).1-(beginStep D j).1|≤size D := by
    rw [endStep,beginStep,origin_succ,Prod.fst_add,add_sub_cancel_left]
    exact (step_length D j).1
  have hm := mul_le_mul (before_length D j) ht (abs_nonneg _) (size_nn D)
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) hB.nn
  apply (hv.add (residual_price hB D j) (drift_cont ..).measurable
    (residual_cont ..).measurable).weaken
  linarith only [hl]

end UV.SlabPhoton.Vacuum

end

/-! Exact subtraction on a physical polygon. The scalar primitives telescope, while the horizontal field retains the full spatial winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (B : Background R) {n : ℕ} (D : Walk n) (z : TwoBandPoint)

def across (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  ∫ r in (0:ℝ)..1,B.field (z.1+(endStep D j).1,z.2+segment D j r) (D j).2
def action (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  vertical B.scalarPart (beginStep D j).1 (endStep D j).1 (beginStep D j).2 z +
    across B D j z
def current (B : Background R) (D : Walk n) (z : TwoBandPoint) := ∑ j, action B D j z

theorem across_removed (j : Fin n) :
    residual B D j z = across B D j z - B.field z (D j).2 := by
  have hc : Continuous (fun r => B.field
      (z.1+(endStep D j).1,z.2+segment D j r) (D j).2) := by
    have hp := B.cf
    unfold segment
    fun_prop
  rw [residual,across]
  simp only [travel]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul]

def timeValue (B : Background R) (D : Walk n) (z : TwoBandPoint) (i : ℕ) :=
  ∫ s in (0:ℝ)..z.1+(origin D i).1,B.scalarPart (s,z.2)

theorem cancel_leg (j : Fin n) :
    action B D j z = changeAt B D j z + B.field z (D j).2 +
      (timeValue B D z (j.val+1)-timeValue B D z j.val) := by
  have hc : Continuous (fun s => B.scalarPart (s,z.2)) :=
    B.cs.comp (continuous_id.prodMk continuous_const)
  have ht : vertical B.scalarPart (beginStep D j).1 (endStep D j).1 0 z =
      timeValue B D z (j.val+1) - timeValue B D z j.val := by
    rw [vertical,add_zero]
    exact primitive_move _ _ hc
  rw [action,changeAt,drift,ht,across_removed]
  ring

theorem cancel_all {w : Wind} (hc : closed R w D) :
    current B D z = (∑ j,changeAt B D j z)+B.field z (lift R w).2 := by
  have ht : (∑ j : Fin n,(timeValue B D z (j.val+1)-timeValue B D z j.val))=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => timeValue B D z (j+1)-timeValue B D z j),
      Finset.sum_range_sub]
    rw [timeValue,timeValue,origin_zero,origin_end,show ∑ j,D j=lift R w from hc]
    simp [lift]
  simp only [current,cancel_leg,Finset.sum_add_distrib,ht,add_zero,←map_sum]
  rw [←Prod.snd_sum,show ∑ j,D j=lift R w from hc]

end UV.SlabPhoton.Vacuum

end

/-! Physical vertices, one independent winding label on each spatial hop and signed carrier intervals. Displacements are always oriented from a vertex to its successor. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


def winding : Wind ≃ TwoBandWinding where
  toFun w := (w 0,w 1,w 2)
  invFun := twoBandWindingVector
  left_inv w := by ext i;fin_cases i <;> rfl
  right_inv _ := rfl

def lifts (R : ℝ) : Wind →+ Step where
  toFun := lift R
  map_zero' := by ext i <;> simp [lift,orderedHopLattice]
  map_add' := by intro i j;ext l <;> simp [lift,orderedHopLattice,mul_add]

theorem lift_coe (R : ℝ) (w : Wind) : lifts R w=(0,wind R (winding w)) := by
  apply Prod.ext
  · rfl
  ext i
  fin_cases i <;> rfl

theorem lift_snd (R : ℝ) (w : Wind) : (lift R w).2=wind R (winding w) :=
  congrArg Prod.snd (lift_coe R w)

variable {n : ℕ}
def cycle (R : ℝ) (w : Fin n → Wind) (v : Walk n) : Walk n :=
  fun j => v (finRotate n j)-v j + lifts R (w j)

theorem cycle_cont (R : ℝ) (w : Fin n → Wind) :
    Continuous (cycle R w) := by unfold cycle;fun_prop

theorem cycle_step (R : ℝ) (w : Fin n → Wind) (v : Walk n) (j : Fin n) :
    cycle R w v j = twoBandForwardStep (side R) (side R) (side R)
      (winding (w j)) (v j) (v (finRotate n j)) := by
  rw [cycle,lift_coe]
  exact Prod.ext (add_zero _) rfl

theorem cycle_closed (R : ℝ) (w : Fin n → Wind) (v : Walk n) :
    closed R (∑ j,w j) (cycle R w v) := by
  simp only [closed,cycle,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate n) v,sub_self,zero_add,←map_sum]
  rfl

theorem rotate_cast (j : Fin n) : finRotate (n+1) j.castSucc=j.succ :=
  finRotate_of_lt j.isLt

variable (R : ℝ) (w : Fin (n+1) → Wind) (v : Walk (n+1))
theorem at_vertex (i : Fin (n+1)) :
    ∃ h : Wind,v 0+beginStep (cycle R w v) i=v i+lifts R h := by
  induction i using Fin.induction with
  | zero =>
    exact ⟨0,by simp [beginStep,origin_zero]⟩
  | succ i ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨h+w i.castSucc,?_⟩
    have hstep : beginStep (cycle R w v) i.succ =
        beginStep (cycle R w v) i.castSucc + cycle R w v i.castSucc :=
      origin_succ _ i.castSucc
    rw [hstep,←add_assoc,hh,map_add,cycle,rotate_cast]
    abel

theorem coordinates (i : Fin (n+1)) :
    (v 0).1 + (beginStep (cycle R w v) i).1 = (v i).1 ∧
    (v 0).1 + (endStep (cycle R w v) i).1 = (v (finRotate _ i)).1 ∧
    ∃ h,(v 0).2+(beginStep (cycle R w v) i).2=(v i).2+wind R h := by
  obtain ⟨h,hh⟩ := at_vertex R w v i
  rw [lift_coe] at hh
  have ht := congrArg Prod.fst hh
  simp only [Prod.fst_add,add_zero] at ht
  refine ⟨ht,?_,winding h,congrArg Prod.snd hh⟩
  rw [endStep,origin_succ,Prod.fst_add,←add_assoc,show
    (v 0).1+(origin (cycle R w v) i.val).1 = (v i).1 from ht,cycle,lift_coe]
  simp

end UV.SlabPhoton.Vacuum

end

/-! Identification with the determinant integrand before any estimates. Every vertical insertion is at the departure position. The straight hop occurs at the arrival time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (B : Background R) {n : ℕ}
def link (B : Background R) (w : Wind) (x y : Step) :=
  twoBandDirectedLinkAction B.field B.scalarPart (side R) (side R) (side R) (winding w) x y

def line (B : Background R) (w : Fin n → Wind) (v : Walk n) :=
  ∑ j,link B (w j) (v j) (v (finRotate _ j))

theorem actual_leg (w : Fin (n+1) → Wind) (v : Walk (n+1)) (i : Fin (n+1)) :
    action B (cycle R w v) i (v 0) = link B (w i) (v i) (v (finRotate _ i)) := by
  obtain ⟨ht,hu,h,hx⟩ := coordinates R w v i
  let a := cycle R w v
  let z := (a i).2
  have hz : z=(twoBandLiftedStep (side R) (side R) (side R)
      (winding (w i)) (v i) (v (finRotate _ i))).2 :=
    by unfold z a;rw [cycle_step];rfl
  have hy (r : ℝ) : (v 0).2+segment a i r=(v i).2+r • z+wind R h := by
    rw [segment,←add_assoc,show (v 0).2+(beginStep a i).2=_ from hx]
    exact add_right_comm ..
  simp only [action,vertical,across,ht,hu,hx,B.ps,link,twoBandDirectedLinkAction]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change B.field (_,(v 0).2+segment a i r) z=_
  rw [hy,B.pf,hz]

theorem actual_current (w : Fin (n+1) → Wind) (v : Walk (n+1)) :
    current B (cycle R w v) (v 0) = line B w v :=
  Finset.sum_congr rfl fun i _ => actual_leg B w v i

theorem link_cont (w : Wind) :
    Continuous (fun z : Step × Step => link B w z.1 z.2) := by
  let inc := fun z : Step × Step => z.2.2-z.1.2+wind R (winding w)
  have hi : Continuous inc := by unfold inc;fun_prop
  have ht : Continuous (fun z : Step × Step =>
      ∫ t in z.1.1..z.2.1,B.scalarPart (t,z.1.2)) := by
    have hm (f : Step × Step → ℝ) (hf : Continuous f) :
        Continuous (fun z => ∫ t in (0:ℝ)..f z,B.scalarPart (t,z.1.2)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ hf
      dsimp [Function.uncurry]
      exact B.cs.comp (by fun_prop)
    have he (z : Step × Step) := primitive_move z.1.1 z.2.1
      (f:=fun t => B.scalarPart (t,z.1.2))
      (B.cs.comp (continuous_id.prodMk continuous_const))
    simp_rw [he]
    exact (hm _ (by fun_prop)).sub (hm _ (by fun_prop))
  refine ht.add (g:=fun z => ∫ r in (0:ℝ)..1,B.field (z.2.1,z.1.2+r • inc z) (inc z)) ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hc := B.cf
  dsimp [Function.uncurry]
  fun_prop

theorem compose_two {X : Type} [TopologicalSpace X] (f : Step → Step → ℝ)
    (hf : Continuous (fun p : Step × Step => f p.1 p.2)) (x y : X → Step)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => f (x t) (y t)) := hf.comp (hx.prodMk hy)

theorem line_cont (w : Fin n → Wind) : Continuous (line B w) := by
  have hc (i j : Fin n) : Continuous (fun v : Walk n => link B (w i) (v i) (v j)) :=
    compose_two (link B (w i)) (link_cont B (w i))
      (fun v : Walk n => v i) (fun v : Walk n => v j)
      (continuous_apply i) (continuous_apply j)
  exact continuous_finset_sum Finset.univ fun i _ => hc i (finRotate n i)

end UV.SlabPhoton.Vacuum

end

/-! A single directed link in the full Gaussian coordinates. The Coulomb source is an oriented interval in carrier time. The transverse source is an oscillator sampled at the arrival time and integrated along the lifted spatial segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R : ℝ} (hr : 0<R) (a : ℝ) (x y : Step) (z : Spatial) (k : Mode)

def verticalSource (R a : ℝ) (x y : Step) (k : Mode) (r : Bool) : Signal :=
  (unitMass R * part r (harmonic R k x.2*(gain R a k/freq R k:ℝ))) • gate x.1 y.1
def along (R : ℝ) (x : Step) (z : Spatial) (k : Mode) (r : Bool) (t : ℝ) :=
  part r (harmonic R k (x.2+t • z))
def mean (R : ℝ) (x : Step) (z : Spatial) (k : Mode) (r : Bool) :=
  ∫ t in (0:ℝ)..1,along R x z k r t
def horizontalSource (hr : 0<R) (a : ℝ) (x y : Step) (z : Spatial) (k : Mode) (d : Ray) :
    Signal :=
  (unitMass R * mean R x z k d.1 * beam R a k d.2 z) • source (freq_pos hr k) y.1
def push (R : ℝ) (w : Wind) (x y : Step) : Spatial := y.2-x.2+wind R (winding w)
def linkSource (hr : 0<R) (a : ℝ) (w : Wind) (x y : Step) (k : Mode) (j : Port) : Signal :=
  match j.2 with
  | none => verticalSource R a x y k j.1
  | some l => horizontalSource hr a x y (push R w x y) k (j.1,l)

theorem along_tangent (R : ℝ) (r : Bool) : Continuous (along R x z k r) :=
  (part r).continuous.comp ((harmonic_cont R k).comp (by fun_prop))

theorem port_sum (f : Port → ℝ) :
    (∑ j, f j)=(∑ r,f (scalar r))+(∑ d,f (ray d)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option,Finset.sum_add_distrib,Ray,Fintype.sum_prod_type,scalar,ray]

variable {s : Finset Mode} {n : Finset Tone} (Y : Coords s n)

theorem scalar_test (Y : Coords s n) (i : s) (j : Port) (u v : ℝ) :
    (∫ t in u..v,potential Y i j t)=⟪signal Y i j,gate u v⟫ := by
  simp only [potential,signal,sum_inner,real_inner_smul_left,gate_sound]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul]
  exact fun h _ => (continuous_const.mul (sound_cont h.val)).intervalIntegrable ..

theorem scalar_profile (R : ℝ) (r : Bool) :
    (∫ t in x.1..y.1,scalarLine R a Y r (t,x.2))=
      ∑ i : s,⟪signal Y i (scalar r),verticalSource R a x y i r⟫ := by
  simp only [scalarLine,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const,scalar_test,Finset.mul_sum,verticalSource,
      real_inner_smul_right]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  exact fun i _ => ((potential_cont Y i (scalar r)).mul continuous_const).intervalIntegrable ..

theorem vector_profile (d : Ray) :
    (∫ t in (0:ℝ)..1,vectorLine hr a Y d (y.1,x.2+t • z) z)=
      ∑ i : s,⟪signal Y i (ray d),horizontalSource hr a x y z i d⟫ := by
  simp only [vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
      horizontalSource,real_inner_smul_right,mean,along,Finset.mul_sum,response]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  intro i _
  exact ((continuous_const.mul (along_tangent x z i R d.1)).mul continuous_const).intervalIntegrable ..

end UV.SlabPhoton.Vacuum

end

/-! Exact product-measure unfolding of the independent spatial lifts while retaining every real carrier time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def region (R : ℝ) : Set Step := univ ×ˢ cube R
def layer (R : ℝ) (n : ℕ) := Set.univ.pi (fun _ : Fin n => region R)
def traceLaw (μ : Measure Step) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance (R : ℝ) : SigmaFinite (full R) := by unfold full;infer_instance

theorem product_layer (R : ℝ) (n : ℕ) :
    traceLaw (full R) n=volume.restrict (layer R n) := by
  have he : full R=volume.restrict (region R) := by
    rw [full,box,region,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ]
  rw [he,layer,volume_pi,Measure.restrict_pi_pi];rfl

theorem product_le (L R : ℝ) (n : ℕ) : traceLaw (slab L R) n ≤ traceLaw (full R) n := by
  let E := Icc (-L) L ×ˢ cube R
  rw [product_layer]
  have he : traceLaw (slab L R) n = volume.restrict (univ.pi fun _ : Fin n => E) := by
    rw [volume_pi,Measure.restrict_pi_pi]
    rfl
  rw [he]
  apply Measure.restrict_mono _ le_rfl
  exact fun z hz i hi => ⟨mem_univ _,(hz i hi).2⟩

def cellMap (R : ℝ) (z : Walk n) (i : Fin n) (j : Fin 3) : ℤ :=
  ⌊(z i).2 j / side R⌋

def stripSet (R : ℝ) (h : Fin n → Wind) : Set (Walk n) := cellMap R ⁻¹' {h}

theorem strip_measurable (R : ℝ) (h : Fin n → Wind) : MeasurableSet (stripSet R h) := by
  apply MeasurableSet.preimage (measurableSet_singleton h)
  apply measurable_pi_lambda;intro i
  apply measurable_pi_lambda;intro j
  exact Int.measurable_floor.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
      (continuous_snd.comp (continuous_apply i))).div_const _).measurable

theorem translated_strip (hr : 0<R) (h : Fin n → Wind) :
    (fun x : Walk n => x + fun i => lifts R (h i)) ⁻¹' stripSet R h=layer R n := by
  ext z
  have hp := side_pos hr
  have he (i j) : ((z i).2 j+side R*(h i j:ℝ))/side R=(z i).2 j/side R+(h i j:ℝ) :=
    by field_simp
  change (fun i j => ⌊((z i).2 j+side R*(h i j:ℝ))/side R⌋)=h ↔ _
  simp only [he,funext_iff,Int.floor_add_intCast,add_eq_right,Int.floor_eq_zero_iff,mem_Ico,
    show ∀ x : ℝ, 0≤x/side R ↔ 0≤x from fun x =>
      by simpa using (le_div_iff₀ hp : (0:ℝ)≤x/side R ↔ _),
    div_lt_one hp]
  simp [layer,region,cube,twoBandTorusCell,Fin.forall_fin_succ]

theorem unfold_lifts (hr : 0<R) (F : Walk n → ℝ≥0∞) :
    (∑' h : Fin n → Wind,∫⁻ z,F (fun i => z i+lifts R (h i)) ∂traceLaw (full R) n)=∫⁻ z,F z := by
  have hU : ⋃ h : Fin n → Wind,stripSet R h=univ :=
    eq_univ_of_forall fun z => mem_iUnion.mpr ⟨cellMap R z,rfl⟩
  have hD : Pairwise (fun h k : Fin n → Wind => Disjoint (stripSet R h) (stripSet R k)) :=
    fun h k hne => Set.disjoint_left.mpr fun _ hh hk => hne (hh.symm.trans hk)
  have hl := lintegral_iUnion (μ:=volume) (strip_measurable R) hD F
  rw [hU,Measure.restrict_univ] at hl
  rw [product_layer]
  refine Eq.trans ?_ hl.symm
  apply tsum_congr
  intro h
  let T := fun i => lifts R (h i)
  letI : (volume : Measure Step).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod];infer_instance
  letI : (volume : Measure (Fin n → Step)).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant (fun _ : Fin n => (volume : Measure Step))
  have he := (measurePreserving_add_right (volume : Measure (Fin n → Step)) T).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight T).measurableEmbedding F (stripSet R h)
  rw [translated_strip hr h] at he
  exact he

end UV.SlabPhoton.Vacuum

end

/-! The change to ordered carrier durations and reduced spatial displacements is triangular and preserves the joint product measure. The basepoint is fixed in this step. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def reduce (R : ℝ) (z : Step) : Step :=
  (z.1,twoBandCellReduce (side R) (side R) (side R) z.2)

theorem reduce_measurable (R : ℝ) : Measurable (reduce R) :=
  measurable_fst.prodMk ((twoBand_cell_reduce_measurable ..).comp measurable_snd)

theorem shift_preserve (hr : 0<R) (z : Step) :
    MeasurePreserving (fun y => reduce R (y-z)) (full R) (full R) :=
  (measurePreserving_sub_right (volume : Measure ℝ) z.1).prod
    (twoBand_cell_origin_preserving (side_pos hr) (side_pos hr) (side_pos hr) z.2)

def rootJoin (z : Step) (v : Walk n) : Walk (n+1) := Fin.cons z v
def raw (z : Step) (v : Walk n) : Walk n :=
  fun i => v i - rootJoin z v i.castSucc
def short (R : ℝ) (z : Step) (v : Walk n) : Walk n :=
  fun i => reduce R (raw z v i)

theorem raw_cons (z y : Step) (v : Walk n) :
    raw z (rootJoin y v)=rootJoin (y-z) (raw y v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [raw,rootJoin]

theorem short_cons (R : ℝ) (z y : Step) (v : Walk n) :
    short R z (rootJoin y v)=rootJoin (reduce R (y-z)) (short R y v) := by
  unfold short
  rw [raw_cons]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [rootJoin]

theorem join_cont (n : ℕ) :
    Continuous (Function.uncurry (rootJoin (n:=n))) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  exact (continuous_apply j).comp continuous_snd

theorem short_meas (R : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (short R (n:=n))) := by
  apply measurable_pi_lambda
  intro i
  exact (reduce_measurable R).comp
    (((measurable_pi_apply i).comp measurable_snd).sub
      ((measurable_pi_apply i.castSucc).comp (join_cont n).measurable))

def split (n : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Step) 0

theorem split_join (z : Step) (v : Walk n) : (split n).symm (z,v) = rootJoin z v := by
  simp [split,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,rootJoin]

theorem split_law (μ : Measure Step) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (split n) (traceLaw μ (n+1)) (μ.prod (traceLaw μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0

theorem short_law (hr : 0<R) (n : ℕ) (z : Step) :
    MeasurePreserving (short R (n:=n) z) (traceLaw (full R) n) (traceLaw (full R) n) := by
  induction n generalizing z with
  | zero =>
    have he : short R (n:=0) z = id := funext fun _ => Subsingleton.elim _ _
    rw [he];exact MeasurePreserving.id _
  | succ n ih =>
    letI : SigmaFinite (traceLaw (full R) n) := by unfold traceLaw;infer_instance
    have hs := split_law (full R) n
    have hp := (shift_preserve hr z).skew_product (short_meas R n)
      (ae_of_all _ fun y => (ih y).map_eq)
    have hh := hs.symm.comp (hp.comp hs)
    convert hh using 1
    funext v
    obtain ⟨⟨y,o⟩,rfl⟩ := (split n).symm.surjective v
    simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply]
    simp only [split_join,short_cons]

end UV.SlabPhoton.Vacuum

end

/-! Independent windings may equivalently be indexed by their sum and all lifts except the return leg. The actual order of the polygon is preserved. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def allocation (n : ℕ) : Wind × (Fin n → Wind) ≃ (Fin (n+1) → Wind) where
  toFun z := Fin.snoc (α:=fun _ => Wind) z.2 (z.1-∑ j,z.2 j)
  invFun f := (∑ j,f j,fun j => f j.castSucc)
  left_inv z := by simp [Fin.sum_univ_castSucc]
  right_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [Fin.sum_univ_castSucc]

def ringWalk (R : ℝ) (w : Wind) (d : Walk n) : Walk (n+1) :=
  Fin.snoc (α:=fun _ => Step) d (lifts R w-∑ j,d j)

theorem ring_first (R : ℝ) (w : Wind) (d : Walk n) (j : Fin n) :
    ringWalk R w d j.castSucc=d j := by simp [ringWalk]

theorem ring_last (R : ℝ) (w : Wind) (d : Walk n) :
    ringWalk R w d (Fin.last n)=orderedHopWindClose (side R) w d := by
  rw [ringWalk,Fin.snoc_last]
  change (0,orderedHopLattice (side R) w)-(∑ j,d j)=_
  apply Prod.ext <;> simp [orderedHopWindClose,orderedHopClosingStep,sub_eq_add_neg]

theorem ring_cont (R : ℝ) (w : Wind) :
    Continuous (ringWalk R w (n:=n)) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [ringWalk,Fin.snoc_last]
    fun_prop
  simp only [ring_first]
  exact continuous_apply _

theorem ring_closed (R : ℝ) (w : Wind) (d : Walk n) : closed R w (ringWalk R w d) := by
  simp [closed,ringWalk,Fin.sum_univ_castSucc]
  rfl

theorem ring_length (R : ℝ) (w : Wind) (d : Walk n) :
    length (ringWalk R w d) = orderedHopWindLength (side R) w d := by
  rw [length,Fin.sum_univ_castSucc,ring_last,add_comm]
  simp only [orderedHopWindLength,ring_first]

theorem determined {w : Wind} {D : Walk (n+1)} (hc : closed R w D) :
    D=ringWalk R w (fun i : Fin n => D i.castSucc) := by
  funext j
  refine Fin.lastCases ?_ (fun j => (ring_first R w (fun i : Fin n => D i.castSucc) j).symm) j
  rw [ringWalk,Fin.snoc_last]
  rw [closed,Fin.sum_univ_castSucc] at hc
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans hc)

theorem allocate (R : ℝ) (w : Wind) (h : Fin n → Wind) (z : Step) (v : Walk n) :
    cycle R (allocation n (w,h)) (rootJoin z v) =
    ringWalk R w (fun i => raw z v i+lifts R (h i)) := by
  have hs : (∑ j, allocation n (w,h) j)=w := by
    simp [allocation,Fin.sum_univ_castSucc]
  have hc := cycle_closed R (allocation n (w,h)) (rootJoin z v)
  rw [hs] at hc
  rw [determined hc]
  apply congrArg (ringWalk R w)
  funext i
  rw [cycle,rotate_cast]
  simp [allocation,rootJoin,raw]

end UV.SlabPhoton.Vacuum

end

/-! Uniform summability of the complete return density after the loss of two powers of the hop count and four powers of the length. The zero winding is kept explicitly. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R)
def fee (m σ g R : ℝ) (d : Walk n) :=
  orderedHopPathEnvelope m σ g 2 4 d + orderedHopWindRemainder m σ g (side R) 2 4 d
def bill (m σ g R : ℝ) (n : ℕ) := ∫ d : Walk n,fee m σ g R d
def cost (m σ g R : ℝ) (w : Wind) (d : Walk n) :=
  orderedHopWindCost m σ g (side R) 2 4 w d

include hR in
theorem large : 1≤side R := by unfold side;nlinarith [Real.pi_gt_three]

include hs in
theorem fee_nn (m g R : ℝ) (d : Walk n) : 0≤fee m σ g R d :=
  add_nonneg (orderedHop_path_envelope_nonneg hs _ _ _) (tsum_nonneg (fun w => by
    split <;> first | exact le_rfl | exact orderedHop_wind_cost_nonneg hs _ _ _ _ _ _ _))

include hs in
theorem bill_nn (m g R : ℝ) (n : ℕ) : 0≤bill m σ g R n :=
  integral_nonneg (fee_nn hs m g R)

include hs hg
theorem fees :
    ∃ C : ℝ,0≤C ∧ ∀ R : ℝ,1≤R →
      (∀ n : ℕ,Integrable (fee (n:=n) m σ g R)) ∧
      Summable (bill m σ g R) ∧ (∑' n,bill m σ g R n) ≤ C := by
  obtain ⟨hi,hz⟩ := orderedHop_path_moments_summable hs hg 2 4
  obtain ⟨δ,C,hd,hc,h⟩ := orderedHop_all_winding_error hs hg 2 4
  refine ⟨(∑' n : ℕ,∫ d : Walk n,orderedHopPathEnvelope m σ g 2 4 d)+C,
    add_nonneg (tsum_nonneg (fun _ => integral_nonneg
      (fun d => orderedHop_path_envelope_nonneg hs _ _ d))) hc,?_⟩
  intro R hr
  obtain ⟨hj,hw,he⟩ := h (side R) (large hr)
  refine ⟨fun n => (hi n).add (hj n),?_⟩
  let F (n : ℕ) := ∫ d : Walk n,orderedHopPathEnvelope m σ g 2 4 d
  let G (n : ℕ) := ∫ d : Walk n,orderedHopWindRemainder m σ g (side R) 2 4 d
  have heq : bill m σ g R=fun n => F n+G n := funext fun n => integral_add (hi n) (hj n)
  rw [heq]
  refine ⟨hz.add hw,?_⟩
  rw [Summable.tsum_add (show Summable F from hz) (show Summable G from hw)]
  exact add_le_add le_rfl (he.trans (mul_le_of_le_one_left hc
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (zero_le_one.trans (large hr))))))

include hR
theorem cost_sum (d : Walk n) :
    (∑' w, ENNReal.ofReal (cost m σ g R w d))=ENNReal.ofReal (fee m σ g R d) := by
  let F (w) := if w=0 then 0 else cost m σ g R w d
  have hf : Summable F := orderedHop_nonzero_cost_summable hs hg (large hR) 2 4 d
  have hn (w) : 0≤F w := by
    unfold F
    split
    · exact le_rfl
    exact orderedHop_wind_cost_nonneg hs _ _ _ _ _ _ _
  have hz : cost m σ g R 0 d=orderedHopPathEnvelope m σ g 2 4 d :=
    orderedHop_zero_winding_density ..
  have he (w) : ENNReal.ofReal (cost m σ g R w d) =
      (if w=0 then ENNReal.ofReal (orderedHopPathEnvelope m σ g 2 4 d) else 0)+
      ENNReal.ofReal (F w) := by by_cases hw : w=0 <;> simp [hw,F,hz]
  simp_rw [he]
  rw [ENNReal.tsum_add,tsum_ite_eq,← ENNReal.ofReal_tsum_of_nonneg hn hf,
    ← ENNReal.ofReal_add (orderedHop_path_envelope_nonneg hs _ _ _) (tsum_nonneg hn)]
  rfl

theorem integrated_cost (n : ℕ) :
    (∑' w,∫⁻ d : Walk n,ENNReal.ofReal (cost m σ g R w d))=
      ENNReal.ofReal (bill m σ g R n) := by
  obtain ⟨_,_,h⟩ := fees hs hg
  have hp (w : Wind) :
      AEMeasurable (fun d : Walk n => ENNReal.ofReal (cost m σ g R w d)) volume :=
    (orderedHop_wind_cost_cont m σ g (side R) 2 4 w).measurable.ennreal_ofReal.aemeasurable
  rw [←lintegral_tsum hp]
  simp_rw [cost_sum hs hg hR]
  exact (ofReal_integral_eq_lintegral_ofReal ((h R hR).1 n)
    (ae_of_all _ fun d => fee_nn hs _ _ _ d)).symm

end UV.SlabPhoton.Vacuum

end

/-! Absolute matter weight with the actual onsite orientation and sign. All windings and both directions of carrier propagation are retained. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R m g σ : ℝ}
def sign (m σ g : ℝ) (D : Walk n) : ℝ :=
  ∏ j,g * orderedHopOrientedWeight m σ (decide (j.val%2=0)) (D j)
def major (m σ g : ℝ) (D : Walk n) : ℝ :=
  |g|^n * ∏ j, orderedHopDensity m σ (D j)

theorem sign_meas (m σ g : ℝ) (n : ℕ) : Measurable (sign (n:=n) m σ g) :=
  Finset.measurable_prod _ fun j _ => measurable_const.mul
    ((orderedHop_oriented_measurable ..).comp (measurable_pi_apply j))

theorem sign_bound (hs : 0<σ) (m g : ℝ) (D : Walk n) :
    |sign m σ g D| ≤ major m σ g D := by
  rw [sign,major,Finset.abs_prod]
  simp only [abs_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun _ _ => orderedHop_oriented_bound hs _ _ _)) (by positivity)

theorem cost_identity (R m σ g : ℝ) (w : Wind) (d : Walk n) :
    cost m σ g R w d =
      major m σ g (ringWalk R w d) * ((1+(n:ℝ))^2 * size (ringWalk R w d)^4) := by
  simp only [cost,orderedHopWindCost,major,size,ring_length,Fin.prod_univ_castSucc,ring_first,ring_last]
  ring

theorem payment (hs : 0<σ) (R m g : ℝ) (w : Wind) (d : Walk n) :
    |sign m σ g (ringWalk R w d)| * ((1+(n:ℝ))^2*size (ringWalk R w d)^4) ≤
    cost m σ g R w d := by
  rw [cost_identity]
  exact mul_le_mul_of_nonneg_right (sign_bound hs ..) (by positivity)

theorem no_marks (hs : 0<σ) (R m g : ℝ) (w : Wind) (d : Walk n) :
    |sign m σ g (ringWalk R w d)| ≤ cost m σ g R w d := by
  refine le_trans (le_mul_of_one_le_right (abs_nonneg _) ?_) (payment hs R m g w d)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    (one_le_pow₀ (le_add_of_nonneg_right (length_nn _)))

theorem current_cont (B : Background R) (n : ℕ) :
    Continuous (fun p : Step × Walk n => current B p.2 p.1) := by
  apply continuous_finset_sum
  intro i _
  have ho : Continuous (fun z : Step × Walk n => beginStep z.2 i) :=
    (origin_cont _).comp continuous_snd
  have he : Continuous (fun z : Step × Walk n => endStep z.2 i) :=
    (origin_cont _).comp continuous_snd
  have hs := B.cs
  have hf := B.cf
  have ht : Continuous (fun z : Step × Walk n =>
      ∫ t in (0:ℝ)..(1:ℝ),B.field (z.1.1+(endStep z.2 i).1,z.1.2+segment z.2 i t) (z.2 i).2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry,segment,beginStep,endStep]
    have h (j : ℕ) := origin_cont (n:=n) j
    fun_prop
  apply Continuous.add _ ht
  have hp (u : Step × Walk n → ℝ) (hu : Continuous u) :
      Continuous (fun z => ∫ t in (0:ℝ)..u z,B.scalarPart (t,z.1.2+(beginStep z.2 i).2)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ hu
    dsimp [Function.uncurry,beginStep]
    have h (j : ℕ) := origin_cont (n:=n) j
    fun_prop
  have hv (z : Step × Walk n) :=
    primitive_move (z.1.1+(beginStep z.2 i).1) (z.1.1+(endStep z.2 i).1)
      (f:=fun t => B.scalarPart (t,z.1.2+(beginStep z.2 i).2))
      (B.cs.comp (continuous_id.prodMk continuous_const))
  simp only [vertical,hv]
  exact (hp _ (continuous_fst.fst.add he.fst)).sub (hp _ (continuous_fst.fst.add ho.fst))

end UV.SlabPhoton.Vacuum

end

/-! Integrate the square of the complete current over the basepoint. The polynomial loss is harmless for the ordered path measure. No contribution is omitted for nonzero winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R U : ℝ} {B : Background R} {n : ℕ}
    (hr : 0<R) (hB : Control B U) {w : Wind} {D : Walk n} (hc : closed R w D)
include hr hB hc

theorem baseline_cost :
    Budget (full R) (fun z => B.field z (lift R w).2) (36*(size D ^4*U)) := by
  have hs : ‖(lift R w).2‖*R≤size D^2 := by
    by_cases h : w=0
    · rw [h,show (lift R 0).2=0 by ext i;simp [lift,orderedHopLattice],norm_zero,zero_mul]
      exact sq_nonneg _
    have hl : ‖(lift R w).2‖≤size D := by
      rw [←show ∑ j,D j=lift R w from hc]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans ((component_small Finset.univ D).trans
        (le_add_of_nonneg_left zero_le_one))
    rw [sq]
    exact mul_le_mul hl (winding_small D hr hc h) hr.le (size_nn D)
  apply (hB.base _).weaken
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) hs 2).trans_eq (by ring)) hB.nn

theorem physical_square :
    Budget (full R) (current B D) (13048 * (1+(n:ℝ))^2*size D^4*U) := by
  have hj := budget_total (fun j => (change_cont D j B).measurable)
    (fun j => change_price hB D j)
  have hh : Continuous (fun z => B.field z (lift R w).2) := B.cf.clm_apply continuous_const
  have ht := hj.add (baseline_cost hr hB hc)
    (Finset.measurable_sum _ fun j _ => (change_cont D j B).measurable) hh.measurable
  apply (ht.congr (fun z => (cancel_all B D z hc).symm)).weaken
  rw [Fintype.card_fin]
  have hu := hB.nn
  nlinarith only [show 0≤size D^4*U by positivity,show 0≤(n:ℝ)*size D^4*U by positivity,
    show 0≤(n:ℝ)^2*size D^4*U by positivity]

end UV.SlabPhoton.Vacuum

end

/-! Unfolding for nonnegative functions. No conditional interchange or a priori integrability of the interacting weight is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def carry (R : ℝ) (z : Step) :=
  winding.symm (-(twoBandCellIndex (side R) (side R) (side R) z.2))

theorem reduce_shift (R : ℝ) (z : Step) : reduce R z=z+lifts R (carry R z) := by
  rw [lift_coe,carry,Equiv.apply_symm_apply]
  exact Prod.ext (add_zero _).symm rfl

def translate (R : ℝ) (h : Fin n → Wind) (d : Walk n) : Walk n :=
  fun i => d i+lifts R (h i)

theorem translate_cont (R : ℝ) (h : Fin n → Wind) :
    Continuous (translate R h) := by unfold translate;fun_prop

theorem carry_sum (R : ℝ) (G : Walk n → ℝ≥0∞) (z : Step) (v : Walk n) :
    (∑' h, G (translate R h (raw z v))) = ∑' h, G (translate R h (short R z v)) := by
  let r := fun i => carry R (raw z v i)
  rw [←(Equiv.addLeft r).tsum_eq]
  apply tsum_congr
  intro h
  apply congrArg G
  funext i
  change raw z v i+lifts R (r i+h i)=reduce R (raw z v i)+lifts R (h i)
  rw [map_add,reduce_shift,←add_assoc]

theorem free_lifts (hr : 0<R) (z : Step) {G : Walk n → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, ∑' h,G (translate R h (raw z v)) ∂traceLaw (full R) n) = ∫⁻ d,G d := by
  have hm (h) : Measurable (fun v => G (translate R h v)) :=
    hG.comp (translate_cont R h).measurable
  have hm' : Measurable (fun v => ∑' h,G (translate R h v)) := Measurable.ennreal_tsum hm
  simp_rw [carry_sum R G z]
  rw [(short_law hr n z).lintegral_comp hm',lintegral_tsum (fun h => (hm h).aemeasurable)]
  exact unfold_lifts hr G

theorem free_ring (hr : 0<R) (z : Step) {F : Walk (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ v,∑' w,F (cycle R w (rootJoin z v)) ∂traceLaw (full R) n) =
      ∑' w,∫⁻ d,F (ringWalk R w d) := by
  have hm (k) : Measurable (fun v : Walk n => F (cycle R (allocation n k) (rootJoin z v))) :=
    hF.comp ((cycle_cont ..).comp ((join_cont n).comp
      (continuous_const.prodMk continuous_id))).measurable
  have he (v : Walk n) :
      (∑' w,F (cycle R w (rootJoin z v))) =
      (∑' k,F (cycle R (allocation n k) (rootJoin z v))) :=
    ((allocation n).tsum_eq _).symm
  simp_rw [he]
  rw [lintegral_tsum (fun k => (hm k).aemeasurable),
    ENNReal.tsum_prod (f:=fun w h => ∫⁻ v,F (cycle R (allocation n (w,h)) (rootJoin z v))
      ∂traceLaw (full R) n)]
  apply tsum_congr
  intro w
  rw [←lintegral_tsum (fun h => (hm (w,h)).aemeasurable)]
  simp_rw [allocate]
  exact free_lifts hr z (G:=fun d => F (ringWalk R w d)) (hF.comp (ring_cont R w).measurable)

end UV.SlabPhoton.Vacuum

end

/-! Fubini on the slab with a nonnegative integrand. Interior carrier vertices are enlarged to the full time line. The root remains in the physical preparation interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ} (hr : 0<R) (L : ℝ)
abbrev law (L R : ℝ) (n : ℕ) := traceLaw (slab L R) n

instance (L R : ℝ) (n : ℕ) : IsFiniteMeasure (law L R n) := by
  unfold law traceLaw
  infer_instance

theorem first_vertex (L R : ℝ) (n : ℕ)
    {G : Walk (n+1) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v,G v ∂law L R (n+1)) =
    ∫⁻ z,∫⁻ v,G (rootJoin z v) ∂law L R n ∂slab L R := by
  have hm := split_law (slab L R) n
  have hm' : MeasurePreserving (Function.uncurry (rootJoin (n:=n)))
      ((slab L R).prod (law L R n)) (law L R (n+1)) := by
    rw [show Function.uncurry (rootJoin (n:=n))=(split n).symm from funext fun z =>
      (split_join z.1 z.2).symm]
    exact hm.symm
  rw [←hm'.lintegral_comp hG]
  exact lintegral_prod _ (hG.comp hm'.measurable).aemeasurable

def asRing (R : ℝ) (F : Step → Walk (n+1) → ℝ≥0∞) (w : Wind) (z : Step) (d : Walk n) :=
  F z (ringWalk R w d)

include hr in
theorem unroll {F : Step → Walk (n+1) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∑' w,∫⁻ v,F (v 0) (cycle R w v) ∂law L R (n+1)) ≤
    ∑' w,∫⁻ d,∫⁻ z,F z (ringWalk R w d) ∂slab L R := by
  have hm (w) : Measurable (fun v : Walk (n+1) => F (v 0) (cycle R w v)) :=
    hF.comp ((measurable_pi_apply 0).prodMk (cycle_cont R w).measurable)
  have hi (w) : Measurable (Function.uncurry (asRing R F w)) :=
    hF.comp (measurable_fst.prodMk ((ring_cont ..).measurable.comp measurable_snd))
  rw [←lintegral_tsum (fun w => (hm w).aemeasurable),
    first_vertex L R n (Measurable.ennreal_tsum hm)]
  apply le_trans (b:=∫⁻ z, ∑' w,∫⁻ d,asRing R F w z d ∂volume ∂slab L R)
  · apply lintegral_mono
    intro z
    have he : Measurable (F z) :=
      hF.comp (measurable_const.prodMk measurable_id)
    apply le_trans _ (free_ring hr z he).le
    exact lintegral_mono' (product_le L R n) (fun v => le_rfl)
  rw [lintegral_tsum (fun w => (hi w).lintegral_prod_right.aemeasurable)]
  apply le_of_eq
  apply tsum_congr
  intro w
  exact lintegral_lintegral_swap (hi w).aemeasurable

end UV.SlabPhoton.Vacuum

end

/-! Per-shape estimates for the actual slab and the joint white norm. The volume factor occurs only in the unmarked estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R U σ : ℝ} (hr : 0<R) (hs : 0<σ)
    {B : Background R} (hB : Control B U)
    (L m g : ℝ) {n : ℕ} (w : Wind) (d : Walk n)

theorem slab_le (L R : ℝ) : slab L R ≤ full R := by
  have hp : full R=volume.restrict (region R) := by
    rw [full,box,region,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ]
  rw [hp]
  exact Measure.restrict_mono (Set.prod_mono (subset_univ _) (Subset.refl _)) le_rfl

include hs in
theorem mass_payment (R : ℝ) :
    (∫⁻ _ : Step, ENNReal.ofReal |sign m σ g (ringWalk R w d)| ∂slab L R) ≤
      ENNReal.ofReal ((slab L R).real univ)*ENNReal.ofReal (cost m σ g R w d) := by
  rw [lintegral_const,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (no_marks hs R m g w d)) _

include hr hs hB in
theorem mark_payment :
    (∫⁻ z, ENNReal.ofReal (|sign m σ g (ringWalk R w d)| *
      current B (ringWalk R w d) z ^2) ∂slab L R) ≤
      ENNReal.ofReal (52192*U)*ENNReal.ofReal (cost m σ g R w d) := by
  let D := ringWalk R w d
  have ht := physical_square hr hB (ring_closed R w d)
  apply (lintegral_mono' (slab_le L R) le_rfl).trans
  simp_rw [ENNReal.ofReal_mul (abs_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ←ofReal_integral_eq_lintegral_ofReal ht.1 (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (abs_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hB.nn)]
  refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (payment hs R m g w d)
    (mul_nonneg (by norm_num) hB.nn))
  have hn : (1+((n+1:ℕ):ℝ))^2≤4*(1+(n:ℝ))^2 := by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤13048))
      (show 0≤size D ^4 by positivity)) hB.nn) (abs_nonneg _))
  exact le_of_eq (by unfold D;ring)

end UV.SlabPhoton.Vacuum

end

/-! The product measure here is the original winding count times the product of the vertex measures in the finite slab. It is kept fixed throughout the approximation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Polygon (n : ℕ) := (Fin n → Wind) × Walk n
def polygons (L R : ℝ) (n : ℕ) : Measure (Polygon n) := Measure.count.prod (law L R n)
instance (L R : ℝ) (n : ℕ) : SigmaFinite (polygons L R n) := by unfold polygons;infer_instance

variable {n : ℕ} {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L : ℝ)
def stepsOf (R : ℝ) (P : Polygon n) := cycle R P.1 P.2
def signed (m σ g R : ℝ) (P : Polygon n) := sign m σ g (stepsOf R P)
def charge (B : Background R) (P : Polygon n) := line B P.1 P.2

theorem pieces {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable X] [MeasurableSingletonClass X] (f : X → Y → Z) (hf : ∀ x,Measurable (f x)) :
    Measurable (Function.uncurry f) := by
  exact measurable_from_prod_countable_right hf

theorem steps_meas (R : ℝ) (n : ℕ) : Measurable (stepsOf (n:=n) R) :=
  pieces (cycle R) (fun w => (cycle_cont R w).measurable)

theorem signed_meas (m σ g R : ℝ) (n : ℕ) : Measurable (signed (n:=n) m σ g R) :=
  (sign_meas m σ g n).comp (steps_meas R n)

theorem charge_meas (B : Background R) (n : ℕ) : Measurable (charge (n:=n) B) :=
  pieces (line B) (fun w => (line_cont B w).measurable)

theorem over_sum {f : Polygon n → ℝ≥0∞} (hf : Measurable f) (R L : ℝ) :
    (∫⁻ P,f P ∂polygons L R n) = ∑' w,∫⁻ v,f (w,v) ∂law L R n := by
  rw [polygons,lintegral_prod _ hf.aemeasurable,lintegral_count]

include hs hg hR in
theorem exchange {F : Step → Walk (n+1) → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {C : ℝ} (hC : 0≤C)
    (h : ∀ w d,(∫⁻ z,F z (ringWalk R w d) ∂slab L R)≤
      ENNReal.ofReal C*ENNReal.ofReal (cost m σ g R w d)) :
    (∑' w,∫⁻ v,F (v 0) (cycle R w v) ∂law L R (n+1)) ≤ ENNReal.ofReal (C*bill m σ g R n) := by
  have hr := zero_lt_one.trans_le hR
  apply (unroll hr L hF).trans
  rw [ENNReal.ofReal_mul hC,←integrated_cost hs hg hR,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (h w)

end UV.SlabPhoton.Vacuum

end

/-! The absolute trace bound pays the full slab volume. The bound with two insertions pays only their Cameron–Martin norm. No photon momentum cutoff enters the constants. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {m σ g R U : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L : ℝ)

theorem from_positive {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Measurable f) (hp : ∀ x,0≤f x) {C : ℝ} (hC : 0≤C)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x,f x ∂μ) ≤ C := by
  have hn : 0 ≤ᵐ[μ] f := ae_of_all μ hp
  have hi : Integrable f μ :=
    ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp h⟩

def capacity (L R : ℝ) := (slab L R).real univ

theorem capacity_nn (L R : ℝ) : 0 ≤ capacity L R := measureReal_nonneg

include hs hg hR
theorem absolute (n : ℕ) :
    Integrable (fun P => |signed m σ g R P|) (polygons L R (n+1)) ∧
    (∫ P,|signed m σ g R P| ∂polygons L R (n+1)) ≤ capacity L R * bill m σ g R n := by
  have h := (signed_meas m σ g R (n+1)).abs
  apply from_positive h (fun _ => abs_nonneg _)
    (mul_nonneg (capacity_nn ..) (bill_nn hs ..))
  rw [over_sum h.ennreal_ofReal]
  exact exchange hs hg hR L (F:=fun _ d => ENNReal.ofReal |sign m σ g d|)
    (((sign_meas m σ g _).abs.comp measurable_snd).ennreal_ofReal)
    (capacity_nn ..) (fun w d => mass_payment hs L m g w d R)

theorem marked {B : Background R} (hB : Control B U) (n : ℕ) :
    Integrable (fun P => |signed m σ g R P| * charge B P ^2) (polygons L R (n+1)) ∧
    (∫ P,|signed m σ g R P| * charge B P ^2 ∂polygons L R (n+1)) ≤
      52192 * U * bill m σ g R n := by
  have h := (signed_meas m σ g R (n+1)).abs.mul ((charge_meas B _).pow_const 2)
  have hu : 0≤52192*U := mul_nonneg (by norm_num) hB.nn
  apply from_positive h (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (mul_nonneg hu (bill_nn hs ..))
  rw [over_sum h.ennreal_ofReal]
  simp only [charge,←actual_current]
  exact exchange hs hg hR L
    (F:=fun z d => ENNReal.ofReal (|sign m σ g d| * current B d z ^2))
    ((((sign_meas m σ g _).abs.comp measurable_snd).mul
      ((current_cont B _).measurable.pow_const 2)).ennreal_ofReal)
    hu (fun w d => mark_payment (zero_lt_one.trans_le hR) hs hB L m g w d)

end UV.SlabPhoton.Vacuum

end

/-! The alternating trace has even length 2k+2. We work with the real part for each word before summing over the lifts. The reality of the full cycle is proved separately. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Path (k : ℕ) := Polygon (2*k+2)
abbrev Lines := ∀ k : ℕ,Path k → ℝ
def phases (J : Lines) := ∀ k,Measurable (J k)
def read (R : ℝ) (B : Background R) : Lines := fun _ P => charge B P
theorem read_meas {R : ℝ} (B : Background R) : phases (read R B) := fun _ => charge_meas B _

def price (m σ g R : ℝ) (k : ℕ) := bill m σ g R (2*k+1)
def words (L R : ℝ) (k : ℕ) := polygons L R (2*k+2)
instance (L R : ℝ) (k : ℕ) : SigmaFinite (words L R k) := by unfold words;infer_instance

def realPart (m σ g R q : ℝ) {k : ℕ} (J : Path k → ℝ) (P : Path k) :=
  signed m σ g R P * Real.cos (q * J P)
def contribution (m σ g R L q : ℝ) {k : ℕ} (J : Path k → ℝ) :=
  (∫ P, realPart m σ g R q J P ∂words L R k) / ((k:ℝ)+1)

def logAt (m σ g R L q : ℝ) (J : Lines) := -(∑' k,contribution m σ g R L q (J k))

variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  {k : ℕ} {J : Path k → ℝ} (hj : Measurable J)

theorem real_le (m σ g R q : ℝ) (J : Path k → ℝ) (P : Path k) :
    ‖realPart m σ g R q J P‖ ≤ |signed m σ g R P| := by
  rw [Real.norm_eq_abs,realPart,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem real_meas (m σ g R q : ℝ) (h : Measurable J) :
    Measurable (realPart m σ g R q J) :=
  (signed_meas m σ g R _).mul ((measurable_const.mul h).cos)

theorem divide_down (x : ℝ) (k : ℕ) : ‖x/((k:ℝ)+1)‖ ≤ ‖x‖ := by
  rw [norm_div,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (k:ℝ)+1)]
  exact div_le_self (norm_nonneg _) (by simp)

include hs in
theorem price_nn (m g R : ℝ) (k : ℕ) : 0≤price m σ g R k := bill_nn hs ..

include hs hg
theorem uniform_budget :
    ∃ C : ℝ,0≤C ∧ ∀ R : ℝ,1≤R →
      Summable (price m σ g R) ∧ (∑' k,price m σ g R k) ≤ C := by
  obtain ⟨C,hC,h⟩ := fees hs hg
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨_,hb,hb'⟩ := h R hR
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by intro a b e;omega
  have hu : Summable (price m σ g R) := hb.comp_injective hi
  exact ⟨hu,(hu.tsum_le_tsum_of_inj _ hi (fun _ _ => bill_nn hs ..)
    (fun _ => le_rfl) hb).trans hb'⟩

include hR
theorem price_sum : Summable (price m σ g R) := by
  obtain ⟨_,_,h⟩ := uniform_budget hs hg
  exact (h R hR).1

include hj
theorem real_int : Integrable (realPart m σ g R q J) (words L R k) :=
  (absolute hs hg hR L (2*k+1)).1.mono' (real_meas m σ g R q hj).aestronglyMeasurable
    (ae_of_all _ (real_le ..))

theorem cycle_le : ‖contribution m σ g R L q J‖ ≤ capacity L R * price m σ g R k := by
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (real_int hs hg hR L q hj).norm
    (absolute hs hg hR L (2*k+1)).1 (real_le ..)).trans (absolute hs hg hR L (2*k+1)).2

end UV.SlabPhoton.Vacuum

end

/-! An absolute bound uniform over every measurable set of phases, including the jointly measurable Gaussian currents. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  {J : Lines} (hj : phases J)

def radius (m σ g R L : ℝ) := capacity L R * ∑' k,price m σ g R k

include hs hg hR hj
theorem series_sum : Summable (fun k => contribution m σ g R L q (J k)) :=
  ((price_sum hs hg hR).mul_left (capacity L R)).of_norm_bounded
    (fun k => cycle_le hs hg hR L q (hj k))

theorem log_abs : |logAt m σ g R L q J| ≤ radius m σ g R L := by
  rw [logAt,abs_neg,←Real.norm_eq_abs,radius,←tsum_mul_left]
  have hh := (series_sum hs hg hR L q hj).norm
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum
    (fun k => cycle_le hs hg hR L q (hj k)) ((price_sum hs hg hR).mul_left _))

end UV.SlabPhoton.Vacuum

end

/-! The rows of the path-current map in the countable Gaussian coordinates. The two quadratures and all three projected unit axes are retained. The independent scalar channel uses the same signed carrier intervals as the vacuum determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R : ℝ}
    (hr : 0<R) (a : ℝ) (Y : Coords s n)

def embed (s : Finset Mode) (n : Finset Tone) : Board s n ↪ Key :=
  ⟨fun i => (i.1.val,i.2.1,i.2.2.val),by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Prod.ext (congrArg (fun b => b.2.1) h) (Subtype.ext (congrArg (fun b => b.2.2) h)))⟩

def row (hr : 0<R) (a : ℝ) (w : Wind) (x y : Step) (i : Key) :=
  ⟪clockBasis i.2.2,linkSource hr a w x y i.1 i.2.1⟫

theorem link_action (w : Wind) (x y : Step) :
    link (fields hr a Y) w x y =
      ∑ i : s,∑ j : Port,⟪signal Y i j,linkSource hr a w x y i j⟫ := by
  let z := push R w x y
  change (∫ t in x.1..y.1,φ R a Y (t,x.2))+
    (∫ t in (0:ℝ)..1,A hr a Y (y.1,x.2+t • z) z)=_
  have hv (r : Bool) : IntervalIntegrable (fun t => scalarLine R a Y r (t,x.2))
      volume x.1 y.1 :=
    ((scalar_cont a Y R r).comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..
  have ht (d : Ray) : IntervalIntegrable
      (fun t : ℝ => vectorLine hr a Y d (y.1,x.2+t • z) z) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have h := vector_cont hr a Y d
    fun_prop
  simp only [φ,A,ContinuousLinearMap.sum_apply]
  rw [intervalIntegral.integral_finset_sum (fun r _ => hv r),
    intervalIntegral.integral_finset_sum (fun d _ => ht d)]
  simp only [scalar_profile,vector_profile]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=Ray)),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [port_sum]
  rfl

theorem link_row (w : Wind) (x y : Step) :
    link (fields hr a Y) w x y =
      ∑ i : Board s n,Y i * row hr a w x y (embed s n i) := by
  rw [link_action]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  simp only [signal,sum_inner,real_inner_smul_left]
  rfl

def feature (hr : 0<R) (a : ℝ) {k : ℕ} (P : Path k) (i : Key) :=
  ∑ j, row hr a (P.1 j) (P.2 j) (P.2 (finRotate _ j)) i

theorem expand {k : ℕ} (P : Path k) :
    charge (fields hr a Y) P =
      ∑ i : Board s n,Y i * feature hr a P (embed s n i) := by
  simp only [charge,line,link_row,feature,Finset.mul_sum]
  exact Finset.sum_comm

theorem feature_meas (k : ℕ) (i : Key) : Measurable (fun P : Path k => feature hr a P i) := by
  classical
  let s := ({i.1} : Finset Mode)
  let n := ({i.2.2} : Finset Tone)
  let b : Board s n := (⟨i.1,Finset.mem_singleton_self _⟩,i.2.1,
    ⟨i.2.2,Finset.mem_singleton_self _⟩)
  let y : Coords s n := fun j => if b=j then 1 else 0
  have he : (fun P : Path k => feature hr a P i) = charge (fields hr a y) := by
    funext P
    rw [expand]
    simp only [y,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rfl
  rw [he]
  exact charge_meas ..

end UV.SlabPhoton.Vacuum

end

/-! Recombine all directed link phases for the actual two-band polygon. Only the charge multiplies the integrated background. The ordered onsite sign stays in the real amplitude. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  (B : Background R) {k : ℕ}
def wave (m σ g R q : ℝ) (B : Background R) (P : Path k) : ℂ :=
  signed m σ g R P * Complex.exp (((q*charge B P:ℝ):ℂ)*Complex.I)

theorem wave_meas (m σ g : ℝ) :
    Measurable (wave (k:=k) m σ g R q B) :=
  (signed_meas m σ g R _).complex_ofReal.mul
    ((((measurable_const.mul (charge_meas B _)).complex_ofReal).mul measurable_const).cexp)

theorem wave_norm (m σ g : ℝ) (P : Path k) :
    ‖wave m σ g R q B P‖=|signed m σ g R P| := by
  rw [wave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem wave_re (m σ g : ℝ) (P : Path k) :
    (wave m σ g R q B P).re=realPart m σ g R q (read R B k) P := by
  simp [wave,Complex.exp_mul_I,realPart,read,Complex.mul_re]

def liftIndex (n : ℕ) := Equiv.arrowCongr (Equiv.refl (Fin n)) winding

theorem wave_identity (m σ g : ℝ) (w : Fin (2*k+2) → Wind) (v : Walk (2*k+2)) :
    wave m σ g R q B (w,v) = twoBandPhysicalPolygon k B.field B.scalarPart
      m q g σ (side R) (side R) (side R) (liftIndex _ w) v := by
  rw [twoBandPhysicalPolygon,Finset.prod_mul_distrib,←Complex.exp_sum]
  simp only [wave,
    signed,sign,stepsOf,cycle_step,Complex.ofReal_prod,charge,line,link,
    Complex.ofReal_mul,Complex.ofReal_sum,←Finset.mul_sum]
  congr 2
  change (q:ℂ)*_ * Complex.I = Complex.I*q*_
  ring

include hs hg hR
theorem wave_int (k : ℕ) :
    Integrable (wave (k:=k) m σ g R q B) (words L R k) :=
  (absolute hs hg hR L (2*k+1)).1.mono' (wave_meas q B m σ g).aestronglyMeasurable
    (ae_of_all _ fun P => (wave_norm q B m σ g P).le)

theorem wave_cycle (k : ℕ) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith)
    let hp := side_pos (zero_lt_one.trans_le hR)
    (∫ P,wave m σ g R q B P ∂words L R k) =
      twoBandSlabClosedCycle L B.cf B.cs hm q g hs hp hp hp k := by
  intro hm hp
  have h := (twoBand_slab_periodic_physical_paths L B.cf B.cs hm q g hs hp hp hp B.pf k).2
  have hi := wave_int hs hg hR L q B k
  unfold words polygons at hi ⊢
  rw [integral_prod _ hi,integral_countable' hi.integral_prod_left]
  simp only [count_real_singleton,one_smul,wave_identity]
  exact ((liftIndex _).tsum_eq _).trans h.tsum_eq

end UV.SlabPhoton.Vacuum

end

/-! The real logarithm used below gives exactly the ordinary relative vacuum determinant. In particular the closed-path series does not introduce an auxiliary model with a different photon law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R : ℝ} (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)
  (B : Background R)

include hs hg hR
theorem closed_value (k : ℕ) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith)
    let hp := side_pos (zero_lt_one.trans_le hR)
    (contribution m σ g R L q (read R B k) : ℂ) =
      twoBandSlabClosedCycle L B.cf B.cs hm q g hs hp hp hp k / (k+1) := by
  intro hm hp
  let z := twoBandSlabClosedCycle L B.cf B.cs hm q g hs hp hp hp k
  have he : z = conj z := twoBand_slab_closed_cycle_real L B.cf B.cs hm q g hs hp hp hp
    (fun t u x => B.pf t x u) k
  have h0 : z.im=0 := by
    have h := congrArg Complex.im he
    rw [Complex.conj_im] at h;linarith
  have hc : (z.re:ℂ) = z := Complex.ext rfl (by simp [h0])
  have hr : (∫ P,(wave m σ g R q B P).re ∂words L R k)=z.re := by
    have h : (∫ P,(wave m σ g R q B P).re ∂words L R k)=
        (∫ P,wave m σ g R q B P ∂words L R k).re :=
      integral_re (wave_int hs hg hR L q B k)
    exact h.trans (congrArg Complex.re (wave_cycle hs hg hR L q B k))
  simp only [wave_re] at hr
  rw [contribution,Complex.ofReal_div,hr,hc,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one]

theorem determinant {I : Type*} [DecidableEq I] (b : HilbertBasis I ℂ (Lp ℂ 2 (slab L R))) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith)
    let hp := side_pos (zero_lt_one.trans_le hR)
    let U := twoBandSlabOperator true L B.cf B.cs hm q g hs hp hp hp
    let V := twoBandSlabOperator false L B.cf B.cs hm q g hs hp hp hp
    schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i)) =
      (Real.exp (logAt m σ g R L q (read R B)):ℂ) := by
  intro hm hp U V
  have h : |g|<m := by linarith [abs_nonneg g]
  have he := (twoBand_slab_relative_cycle_value L B.cf B.cs q hs hp hp hp b h).2.1
  refine he.trans ?_
  rw [Complex.ofReal_exp,logAt,Complex.ofReal_neg,Complex.ofReal_tsum]
  congr 2
  exact tsum_congr fun k => (closed_value hs hg hR L q B k).symm

end UV.SlabPhoton.Vacuum

end

/-! At fixed volume and sampling depth the scalar and transverse profile squares are summable. Use both lattice tail estimates, with the zero mode deleted before taking the inverse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a)
def tariff (R a : ℝ) (d : ℕ) (k : Mode) := gain R a k ^2 / freq R k ^ d

include hr ha
theorem tariff_sum (d : ℕ) (hd : d=1 ∨ d=2) : Summable (tariff R a d) := by
  let f := fun i : OrderedHopWinding => if i = 0 then (0:ℝ≥0∞) else
    ENNReal.ofReal (exp (-(2*a*‖orderedTorusMomentum (fun _ => 1/R) i‖))/
      ‖orderedTorusMomentum (fun _ => 1/R) i‖^d)
  have h := ordered_torus_spatial_chord_budgets (δ:=fun _ => 1/R)
    (one_div_pos.mpr hr) (fun _ => le_rfl) ha
  have hfin : (∑' i,f i) ≠ ∞ := by
    apply ne_of_lt
    rcases hd with rfl|rfl
    · simp only [f,pow_one]
      exact h.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact h.2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hs := (ENNReal.summable_toReal hfin).comp_injective (Subtype.val_injective (p:=fun i => i≠0))
  refine hs.congr fun i => ?_
  have he : gain R a i ^2 = exp (-(2*a*freq R i)) := by
    rw [gain,←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [Function.comp_apply,tariff,he]
  simp only [f,if_neg i.property]
  exact ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (pow_nonneg (norm_nonneg _) _))

end UV.SlabPhoton.Vacuum

end

/-! Norm of a directed scalar or transverse leg before the carrier basis is chosen. The incoming spatial location is used in the scalar factor, the outgoing carrier coordinate in the transverse one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (x y : Step) (z : Spatial) (k : Mode)

theorem mean_le (R : ℝ) (r : Bool) : |mean R x z k r| ≤ 1 := by
  have h (t : ℝ) : ‖along R x z k r t‖ ≤ 1 := by
    rw [along,Real.norm_eq_abs]
    exact (part_le ..).trans_eq (harmonic_unit ..)
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=1) (fun t _ => h t))

theorem beam_mark (R a : ℝ) (l : Fin 3) : |beam R a k l z| ≤ gain R a k * ‖z‖ := by
  simp only [beam,ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,abs_mul]
  have h : 0<gain R a k := exp_pos _
  rw [abs_of_pos h]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (polarization_norm ..))) h.le

theorem vertical_le (R a : ℝ) (r : Bool) :
    ‖verticalSource R a x y k r‖^2 ≤
      unitMass R ^2 * |y.1-x.1| * tariff R a 2 k := by
  have hp := part_le r (harmonic R k x.2*(gain R a k/freq R k:ℝ))
  rw [norm_mul,harmonic_unit,one_mul,Complex.norm_real,Real.norm_eq_abs] at hp
  rw [verticalSource,norm_smul,Real.norm_eq_abs,abs_mul,mul_pow,mul_pow,sq_abs,gate_sq]
  have htt := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,div_pow] at htt
  rw [tariff,mul_right_comm (unitMass R ^2) |y.1-x.1|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htt (sq_nonneg _)) (abs_nonneg _)

include hr in
theorem horizontal_le (a : ℝ) (d : Ray) :
    ‖horizontalSource hr a x y z k d‖^2 ≤
      (unitMass R ^2 * ‖z‖^2 / 2) * tariff R a 1 k := by
  have hh : |mean R x z k d.1 * beam R a k d.2 z| ≤ gain R a k * ‖z‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mean_le ..)).trans (beam_mark ..)
  have h := freq_pos hr k
  rw [horizontalSource,norm_smul,Real.norm_eq_abs,mul_assoc,abs_mul,mul_pow,mul_pow,
    sq_abs,source_sq]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh 2) (sq_nonneg _))
      (by positivity)).trans_eq ?_
  rw [tariff,pow_one];ring

end UV.SlabPhoton.Vacuum

end

