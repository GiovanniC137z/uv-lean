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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import UV.ContinueTwoBandSlabPositive
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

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
  have hi : Function.Injective (fun k : ℕ => 2*k+1) := by intro a b e;dsimp at e;omega
  have hu : Summable (price m σ g R) := hb.comp_injective hi
  exact ⟨hu,(hu.tsum_le_tsum_of_inj (g:=bill m σ g R) _ hi (fun i _ => bill_nn hs m g R i)
    (fun _ => le_rfl) hb).trans hb'⟩

include hR
theorem price_sum : Summable (price m σ g R) := by
  obtain ⟨_,_,h⟩ := uniform_budget hs hg
  exact (h R hR).1

include hj
theorem real_int : Integrable (realPart m σ g R q J) (words L R k) :=
  (absolute hs hg hR L (2*k+1)).1.mono' (real_meas m σ g R q hj).aestronglyMeasurable
    (ae_of_all _ (real_le m σ g R q J))

theorem cycle_le : ‖contribution m σ g R L q J‖ ≤ capacity L R * price m σ g R k := by
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (real_int hs hg hR L q hj).norm
    (absolute hs hg hR L (2*k+1)).1 (real_le m σ g R q J)).trans (absolute hs hg hR L (2*k+1)).2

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
  conv_rhs => rw [Fintype.sum_prod_type]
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

/-! A direct one-dimensional transport proof for the comparison of
Gaussian projections. Use strictly positive continuous densities,
as is the case for the exponential of a real loop logarithm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

structure Density (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x,0<f x
  int : Integrable f

def prim (f : ℝ → ℝ) (x : ℝ) := (∫ t in Iic (0:ℝ),f t)+(∫ t in (0:ℝ)..x,f t)

variable {f : ℝ → ℝ} (h : Density f)
include h

theorem prim_step (x : ℝ) : HasDerivAt (prim f) (f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
    (h.cont.stronglyMeasurableAtFilter _ _) h.cont.continuousAt).const_add _

theorem prim_strict : StrictMono (prim f) :=
  strictMono_of_hasDerivAt_pos (prim_step h) h.pos

theorem prim_lower : Tendsto (prim f) atBot (𝓝 0) := by
  have ht := intervalIntegral_tendsto_integral_Iic (0:ℝ) (h.int.integrableOn)
    (show Tendsto (fun x : ℝ => x) atBot atBot from tendsto_id)
  have he (x : ℝ) : prim f x=(∫ t in Iic (0:ℝ),f t)-(∫ t in x..0,f t) := by
    rw [prim,intervalIntegral.integral_symm,sub_eq_add_neg]
  rw [funext he]
  simpa only [sub_self] using (tendsto_const_nhds (x:=∫ t in Iic (0:ℝ),f t)).sub ht

theorem prim_upper : Tendsto (prim f) atTop (𝓝 (∫ t,f t)) := by
  have ht := intervalIntegral_tendsto_integral_Ioi (0:ℝ) h.int.integrableOn
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have hh := integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) h.int
  rw [compl_Iic] at hh
  rw [←hh]
  exact tendsto_const_nhds.add ht

theorem prim_range (x : ℝ) : prim f x∈Ioo 0 (∫ t,f t) := by
  have hl : 0≤prim f (x-1) := le_of_tendsto (prim_lower h)
    ((eventually_le_atBot (x-1)).mono fun _ hy => (prim_strict h).monotone hy)
  have hr : prim f (x+1)≤∫ t,f t := ge_of_tendsto (prim_upper h)
    ((eventually_ge_atTop (x+1)).mono fun _ hy => (prim_strict h).monotone hy)
  exact ⟨hl.trans_lt (prim_strict h (by linarith)),(prim_strict h (by linarith)).trans_le hr⟩

theorem total_pos : 0<∫ t,f t :=
  (prim_range h 0).1.trans (prim_range h 0).2

theorem onto {x : ℝ} (hx : x∈Ioo 0 (∫ t,f t)) : x∈range (prim f) := by
  obtain ⟨u,hu⟩ := ((prim_lower h).eventually (eventually_lt_nhds hx.1)).exists
  obtain ⟨v,hv⟩ := ((prim_upper h).eventually (eventually_gt_nhds hx.2)).exists
  exact intermediate_value_univ u v (continuous_iff_continuousAt.mpr
    fun y => (prim_step h y).continuousAt) ⟨hu.le,hv.le⟩

end UV.SlabPhoton

end

/-! Quantile map for two positive densities. Work only in the open
range of the cumulative integral, where its inverse is differentiable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open Function
variable {f g : ℝ → ℝ}

theorem inverse_step (h : Density f) {x : ℝ} (hx : x∈Ioo 0 (∫ t,f t)) :
    HasDerivAt (invFun (prim f)) (f (invFun (prim f) x))⁻¹ x := by
  have he : ∀ᶠ y in 𝓝 x,prim f (invFun (prim f) y)=y :=
    (eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)).mono fun _ hy => invFun_eq (onto h hy)
  have hc : ContinuousAt (invFun (prim f)) x := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have ha' := prim_strict h ha
      rw [he.self_of_nhds] at ha'
      filter_upwards [he,eventually_gt_nhds ha'] with y hy hy'
      apply (prim_strict h).lt_iff_lt.mp
      rwa [hy]
    · intro a ha
      have ha' := prim_strict h ha
      rw [he.self_of_nhds] at ha'
      filter_upwards [he,eventually_lt_nhds ha'] with y hy hy'
      apply (prim_strict h).lt_iff_lt.mp
      rwa [hy]
  exact HasDerivAt.of_local_left_inverse hc (prim_step h _) (h.pos _).ne' he

def ratio (f g : ℝ → ℝ) := (∫ x,g x)/(∫ x,f x)
def push (f g : ℝ → ℝ) (x : ℝ) := invFun (prim g) (ratio f g*prim f x)

theorem ratio_pos (hf : Density f) (hg : Density g) : 0<ratio f g :=
  div_pos (total_pos hg) (total_pos hf)

theorem ratio_id (hf : Density f) (g : ℝ → ℝ) :
    ratio f g*(∫ x,f x)=(∫ x,g x) := div_mul_cancel₀ _ (total_pos hf).ne'

theorem push_step (hf : Density f) (hg : Density g) (x : ℝ) :
    HasDerivAt (push f g) (ratio f g*f x/g (push f g x)) x := by
  have hp := ratio_pos hf hg
  have hy : ratio f g * prim f x ∈ Ioo 0 (∫ t,g t) :=
    ⟨mul_pos hp (prim_range hf x).1,(mul_lt_mul_of_pos_left
      (prim_range hf x).2 hp).trans_eq (ratio_id hf g)⟩
  have hd := (inverse_step hg hy).comp x ((prim_step hf x).const_mul (ratio f g))
  rw [div_eq_mul_inv,mul_comm]
  exact hd

end UV.SlabPhoton

end

/-! The one-dimensional midpoint inequality. Compare the cumulative
integral at the transported midpoint by its derivative. This avoids
any appeal to an external variance or convexity theorem. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

theorem mean_slope {a b c r : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hr : 0<r) (h : a*b≤c^2) :
    Real.sqrt r*a ≤ c*((1+r*a/b)/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = a*b*(r*a/b) := by rw [mul_pow,Real.sq_sqrt hr.le];field_simp
    _ ≤ c^2*(r*a/b) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-r*a/b)]) (sq_nonneg _)

variable {f g h : ℝ → ℝ} (hf : Density f) (hg : Density g) (hh : Density h)
    (hm : ∀ x y,f x*g y≤h ((x+y)/2)^2)

def excess (f g h : ℝ → ℝ) (x : ℝ) :=
  prim h ((x+push f g x)/2)-Real.sqrt (ratio f g)*prim f x

include hf hg hh hm
theorem excess_mono : Monotone (excess f g h) := by
  have hd (x : ℝ) : HasDerivAt (excess f g h)
      (h ((x+push f g x)/2)*((1+ratio f g*f x/g (push f g x))/2)-
        Real.sqrt (ratio f g)*f x) x :=
    ((prim_step hh _).comp x (((hasDerivAt_id' x).fun_add (push_step hf hg x)).div_const 2)).fun_sub
      ((prim_step hf x).const_mul _)
  apply monotone_of_hasDerivAt_nonneg hd
  intro x
  exact sub_nonneg.mpr (mean_slope (hf.pos _) (hg.pos _) (hh.pos _) (ratio_pos hf hg) (hm _ _))

theorem midpoint_line : (∫ x,f x)*(∫ x,g x)≤(∫ x,h x)^2 := by
  have he (x : ℝ) : 0≤excess f g h x := by
    have ht := (prim_lower hf).const_mul (Real.sqrt (ratio f g))
    rw [mul_zero] at ht
    have hz := ht.neg
    rw [neg_zero] at hz
    apply le_of_tendsto hz
    filter_upwards [eventually_le_atBot x] with y hy
    apply le_trans _ (excess_mono hf hg hh hm hy)
    simp only [excess,sub_eq_add_neg]
    exact le_add_of_nonneg_left (prim_range hh _).1.le
  have hu : Real.sqrt (ratio f g)*(∫ x,f x) ≤ ∫ x,h x := by
    refine le_of_tendsto ((prim_upper hf).const_mul _) (.of_forall fun x => ?_)
    exact (sub_nonneg.mp (he x)).trans (prim_range hh _).2.le
  have hc := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (total_pos hf).le) hu 2
  rw [mul_pow,Real.sq_sqrt (ratio_pos hf hg).le,pow_two,←mul_assoc,ratio_id hf g,mul_comm] at hc
  exact hc

end UV.SlabPhoton

end

/-! Finite Gaussian coordinates. The class of densities bounded by
a multiple of the broader Gaussian is closed under marginalization.
All integral comparisons below use Lebesgue measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
abbrev Cube (n : ℕ) := Fin n → ℝ
def broad (x : ℝ) := Real.exp (-(1/4:ℝ)*x^2)
variable {n : ℕ}

def wide (x : Cube n) := ∏ i,broad (x i)

theorem broad_int : Integrable broad := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
theorem wide_int (n : ℕ) : Integrable (wide (n:=n)) :=
  Integrable.fintype_prod (fun _ => broad_int)

theorem wide_pos (x : Cube n) : 0<wide x := Finset.prod_pos (fun _ _ => Real.exp_pos _)

theorem wide_le (x : Cube n) : wide x≤1 := by
  exact Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun _ _ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

structure Light (f : Cube n → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x,0<f x
  dom : ∃ C : ℝ,0≤C ∧ ∀ x,f x≤C*wide x

theorem light_int {f : Cube n → ℝ} (h : Light f) : Integrable f := by
  obtain ⟨C,_,hc⟩ := h.dom
  exact ((wide_int _).const_mul C).mono' h.cont.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (h.pos x).le]
    exact hc x)

def splice (p : ℝ × Cube n) : Cube (n+1) := Fin.cons p.1 p.2

theorem splice_cont (n : ℕ) : Continuous (splice (n:=n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [splice]
    exact continuous_fst
  · simp [splice]
    fun_prop

theorem splice_preserve (n : ℕ) : MeasurePreserving (splice (n:=n)) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm =
      (splice (n:=n) : ℝ × Cube n → Cube (n+1)) := by
    funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,splice]
  rw [←he]
  exact h

theorem splice_wide (x : Cube n) (t : ℝ) : wide (splice (t,x))=broad t*wide x := by
  simp only [wide,Fin.prod_univ_succ,splice,Fin.cons_zero,Fin.cons_succ]

def marg (f : Cube (n+1) → ℝ) (x : Cube n) := ∫ t,f (splice (t,x))

variable {f : Cube (n+1) → ℝ} (h : Light f)
include h

theorem slice_density (x : Cube n) : Density (fun t => f (splice (t,x))) := by
  have hc : Continuous (fun t => f (splice (t,x))) :=
    h.cont.comp ((splice_cont n).comp (continuous_id.prodMk continuous_const))
  obtain ⟨C,hC,hb⟩ := h.dom
  refine ⟨hc,fun _ => h.pos _,((broad_int.const_mul C).mul_const (wide x)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)⟩
  rw [Real.norm_of_nonneg (h.pos _).le, mul_assoc,← splice_wide]
  exact hb _

end UV.SlabPhoton

end

/-! A midpoint comparison survives each integration of one coordinate.
The Gaussian domination justifies all passages to these marginals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {f : Cube (n+1) → ℝ} (hf : Light f)

include hf
theorem marg_cont : Continuous (marg f) := by
  obtain ⟨C,hC,hb⟩ := hf.dom
  rw [continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated (F:=fun y t => f (splice (t,y))) (bound:=fun t => C*broad t)
    (.of_forall fun y => (slice_density hf y).cont.aestronglyMeasurable)
    (.of_forall fun y => ae_of_all _ fun t => ?_) (broad_int.const_mul _) ?_
  · rw [Real.norm_of_nonneg (hf.pos _).le]
    apply (hb _).trans
    rw [splice_wide,←mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hC (Real.exp_pos _).le) (wide_le _)
  exact ae_of_all _ fun t => (hf.cont.comp ((splice_cont n).comp
    ((continuous_const (y:=t)).prodMk continuous_id))).continuousAt

theorem marg_light : Light (marg f) := by
  obtain ⟨C,hC,hb⟩ := hf.dom
  refine ⟨marg_cont hf,fun x => total_pos (slice_density hf x),
    C*(∫ t,broad t),mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le),fun x => ?_⟩
  rw [←integral_const_mul,←integral_mul_const]
  apply integral_mono (slice_density hf x).int ((broad_int.const_mul C).mul_const (wide x))
  intro t
  dsimp only
  rw [mul_assoc,←splice_wide]
  exact hb _

theorem marg_integral : (∫ x,marg f x)=∫ x,f x := by
  have hp := splice_preserve n
  have hi : Integrable (fun p : ℝ × Cube n => f (splice p)) :=
    hp.integrable_comp_of_integrable (light_int hf)
  unfold marg
  rw [← integral_prod_symm _ hi]
  have he := integral_map hp.measurable.aemeasurable
    (hf.cont.aestronglyMeasurable (μ:=Measure.map splice (volume (α:=ℝ × Cube n))))
  rw [hp.map_eq] at he
  exact he.symm

omit hf
def midpoint {n : ℕ} (x y : Cube n) := fun i => (x i+y i)/2

theorem splice_mid (x y : Cube n) (r s : ℝ) :
    midpoint (splice (r,x)) (splice (s,y))=splice ((r+s)/2,midpoint x y) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [midpoint,splice]

theorem mass_empty (f : Cube 0 → ℝ) : (∫ x,f x)=f 0 := by
  have he : f=fun _ => f 0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
  calc
    _ = ∫ _ : Cube 0,f 0 := congrArg (fun g : Cube 0 → ℝ => ∫ x,g x) he
    _ = f 0 := by
      have hh : (volume : Measure (Cube 0)) univ=1 :=
        Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
      simp only [integral_const,measureReal_def,hh,ENNReal.toReal_one,one_smul]

theorem midpoint_cube {n : ℕ} {f g h : Cube n → ℝ} (hf : Light f) (hg : Light g)
    (hh : Light h) (hm : ∀ x y,f x*g y ≤ h (midpoint x y)^2) :
    (∫ x,f x)*(∫ x,g x)≤(∫ x,h x)^2 := by
  induction n with
  | zero =>
    rw [mass_empty,mass_empty,mass_empty]
    simpa only [show midpoint (0:Cube 0) 0=0 from Subsingleton.elim _ _] using hm 0 0
  | succ n ih =>
    rw [←marg_integral hf,←marg_integral hg,←marg_integral hh]
    apply ih (marg_light hf) (marg_light hg) (marg_light hh)
    intro x y
    exact midpoint_line (slice_density hf x) (slice_density hg y)
      (slice_density hh (midpoint x y)) fun r s => by simpa only [splice_mid] using hm (splice (r,x)) (splice (s,y))

end UV.SlabPhoton

end

/-! Real coordinates in the free Gaussian metric. The mixed estimate
will use the joint metric of the horizontal transverse block and
the instantaneous temporal block. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ}
def quad (u : Cube n) := ∑ i,u i^2
def probe (u x : Cube n) := ∑ i,u i*x i

theorem quad_nonneg (u : Cube n) : 0≤quad u := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem probe_cont (u : Cube n) : Continuous (probe u) := by unfold probe;fun_prop
theorem quad_cont (n) : Continuous (quad (n:=n)) := by unfold quad;fun_prop

theorem quad_smul (u : Cube n) (s : ℝ) : quad (s • u)=s^2 * quad u := by
  simp only [quad,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem even_quad (x h : Cube n) :
    quad (x+h)+quad (x-h)=2*quad x+2*quad h := by
  simp only [quad,Finset.mul_sum,←Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_diff (u x h : Cube n) : probe u (x+h)-probe u (x-h)=2*probe u h := by
  simp only [probe,Finset.mul_sum,←Finset.sum_sub_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pair_scale (u : Cube n) (s : ℝ) : probe u (s • u)=s*quad u := by
  simp only [probe,quad,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem quad_gap (x u : Cube n) (r : ℝ) :
    quad (x-r • u)=quad x-2*r*probe u x+r^2*quad u := by
  simp only [quad,probe,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

def freePrice (u : Cube n) (t a : ℝ) := t^2*quad u/a

theorem optimized (u h : Cube n) (t : ℝ) {a : ℝ} (ha : 0<a) :
    2*t*probe u h-a*quad h ≤ freePrice u t a := by
  have hn := quad_nonneg (h-(t/a) • u)
  rw [quad_gap] at hn
  have he : freePrice u t a-(2*t*probe u h-a*quad h)=
      a*(quad h-2*(t/a)*probe u h+(t/a)^2*quad u) := by
    unfold freePrice
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg ha.le hn)

theorem optimum (u : Cube n) (t : ℝ) {a : ℝ} (ha : 0<a) :
    2*t*probe u ((t/a) • u)-a*quad ((t/a) • u)=freePrice u t a := by
  rw [pair_scale,quad_smul,freePrice]
  field_simp
  ring

theorem wide_eq (x : Cube n) : wide x=Real.exp (-(1/4:ℝ)*quad x) := by
  rw [wide,quad,Finset.mul_sum,Real.exp_sum]
  rfl

end UV.SlabPhoton

end

/-! The logarithm is bounded at each finite volume. Only its
central second difference will have to be uniform in volume.
Every real linear tilt is integrable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ}
structure BoundedLog (V : Cube n → ℝ) : Prop where
  cont : Continuous V
  top : ∃ A : ℝ,∀ x,V x≤A

def Curvature (V : Cube n → ℝ) (δ : ℝ) :=
  ∀ x h, |V (x+h)+V (x-h)-2*V x| ≤ δ*quad h

def exponent (V : Cube n → ℝ) (u : Cube n) (t : ℝ) (x : Cube n) :=
  V x-quad x/2+t*probe u x
def tilt (V : Cube n → ℝ) (u : Cube n) (t : ℝ) (x : Cube n) :=
  Real.exp (exponent V u t x)
def Z (V : Cube n → ℝ) (u : Cube n) (t : ℝ) := ∫ x,tilt V u t x

theorem exponent_pair (V : Cube n → ℝ) (u x h : Cube n) (t : ℝ) :
    exponent V u t (x+h)+exponent V u (-t) (x-h) =
      2*exponent V u 0 x+(V (x+h)+V (x-h)-2*V x)+(2*t*probe u h-quad h) := by
  unfold exponent
  linear_combination -1/2 * even_quad x h + t * pair_diff u x h

variable {V : Cube n → ℝ} (hv : BoundedLog V)
include hv
theorem tilt_light (u : Cube n) (t : ℝ) : Light (tilt V u t) := by
  obtain ⟨A,hA⟩ := hv.top
  refine ⟨((hv.cont.sub ((quad_cont n).div_const _)).add
    (continuous_const.mul (probe_cont u))).rexp,fun _ => Real.exp_pos _,
    Real.exp (A+t^2*quad u),(Real.exp_pos _).le,fun x => ?_⟩
  rw [tilt,exponent,wide_eq,←Real.exp_add,Real.exp_le_exp]
  have h := quad_nonneg (x-(2*t) • u)
  rw [quad_gap] at h
  linarith [hA x]

theorem Z_pos (u : Cube n) (t : ℝ) : 0<Z V u t := by
  have h := tilt_light hv u t
  exact integral_pos_of_integrable_nonneg_nonzero h.cont (light_int h)
    (fun x => (h.pos x).le) (h.pos 0).ne'

omit hv
theorem light_scale {f : Cube n → ℝ} (h : Light f) {c : ℝ} (hc : 0<c) :
    Light (fun x => c*f x) := by
  obtain ⟨A,ha,hA⟩ := h.dom
  exact ⟨continuous_const.mul h.cont,fun _ => mul_pos hc (h.pos _),
    c*A,mul_nonneg hc.le ha,fun x => by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hA x) hc.le⟩

end UV.SlabPhoton

end

/-! The product of opposite source tilts satisfies two sharp
Gaussian bounds. The lower bound uses only a translation and an
integrated arithmetic-geometric mean inequality. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} {δ : ℝ}

theorem weighted_mean {a b c r s : ℝ} (hr : 0<r) (hs : 0<s)
    (ha : 0<a) (hb : 0<b) (hc : c^2≤a*b) :
    2*Real.sqrt (r*s)*c ≤ s*a+r*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hr.le hs.le)]
  nlinarith [sq_nonneg (s*a-r*b),mul_le_mul_of_nonneg_left hc (mul_pos hr hs).le]

theorem integrated_mean {f g h : Cube n → ℝ} (hf : Light f) (hg : Light g)
    (hh : Light h) (p : Cube n) (he : ∀ x,h x^2≤f (x+p)*g (x-p)) :
    (∫ x,h x)^2 ≤ (∫ x,f x)*(∫ x,g x) := by
  let r := ∫ x,f x
  let s := ∫ x,g x
  have hr : 0<r := integral_pos_of_integrable_nonneg_nonzero hf.cont (light_int hf)
    (fun x => (hf.pos x).le) (hf.pos 0).ne'
  have hs : 0<s := integral_pos_of_integrable_nonneg_nonzero hg.cont (light_int hg)
    (fun x => (hg.pos x).le) (hg.pos 0).ne'
  have hi := (light_int hf).comp_add_right p
  have hj := (light_int hg).comp_sub_right p
  have h₁ := integral_mono ((light_int hh).const_mul (2*Real.sqrt (r*s)))
    ((hi.const_mul s).add (hj.const_mul r))
    (fun x => weighted_mean hr hs (hf.pos _) (hg.pos _) (he x))
  simp only [Pi.add_apply] at h₁
  rw [integral_add (hi.const_mul s) (hj.const_mul r),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add_right_eq_self,integral_sub_right_eq_self] at h₁
  have h₂ : 2*Real.sqrt (r*s)*(∫ x,h x)≤s*r+r*s := h₁
  have ht := Real.sqrt_pos.mpr (mul_pos hr hs)
  have hu : (∫ x,h x)≤Real.sqrt (r*s) := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith [Real.sq_sqrt (mul_pos hr hs).le]
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => (hh.pos _).le) hu 2).trans_eq
    (Real.sq_sqrt (mul_pos hr hs).le)

variable (hv : BoundedLog V) (hd : Curvature V δ) (u : Cube n) (t : ℝ)
def comparison (V : Cube n → ℝ) (u : Cube n) (t a : ℝ) :=
  Real.exp (freePrice u t a)*Z V u 0 ^2
def twoTilts (V : Cube n → ℝ) (u : Cube n) (t : ℝ) := Z V u t*Z V u (-t)

theorem price_eq (a : ℝ) :
    comparison V u t a=(∫ x,Real.exp (freePrice u t a/2)*tilt V u 0 x)^2 := by
  rw [comparison,integral_const_mul,mul_pow,← Real.exp_nat_mul,Z]
  norm_num
  left
  ring

include hv hd
theorem tilt_upper (hδ : δ<1) : twoTilts V u t≤comparison V u t (1-δ) := by
  rw [price_eq]
  apply midpoint_cube (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _))
  intro x y
  let p : Cube n := fun i => (x i-y i)/2
  have hx : midpoint x y+p=x := by ext; simp only [Pi.add_apply,midpoint,p];ring
  have hy : midpoint x y-p=y := by ext; simp only [Pi.sub_apply,midpoint,p];ring
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have he := exponent_pair V u (midpoint x y) p t
  rw [hx,hy] at he
  have hu := (abs_le.mp (hd (midpoint x y) p)).2
  rw [hx,hy] at hu
  linarith [optimized u p t (sub_pos.mpr hδ)]

theorem tilt_lower (hδ : 0≤δ) : comparison V u t (1+δ)≤twoTilts V u t := by
  rw [price_eq]
  let p := (t/(1+δ)) • u
  apply integrated_mean (tilt_light hv u t) (tilt_light hv u (-t))
    (light_scale (tilt_light hv u 0) (Real.exp_pos _)) p
  intro x
  simp only [tilt,←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat]
  have ht : 2*t*probe u p-(1+δ)*quad p=freePrice u t (1+δ) :=
    optimum u t (by positivity)
  linarith [exponent_pair V u x p t,(abs_le.mp (hd x p)).1]

end UV.SlabPhoton

end

/-! Differentiate a real exponential tilt under the integral. The
dominant consists of two fixed tilts of the same density, one in
each direction, and controls every prescribed polynomial order. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)
def inserted (V : Cube n → ℝ) (u : Cube n) (j : ℕ) (t : ℝ) (x : Cube n) :=
  (probe u x)^j*tilt V u t x

theorem cost_exp (y : ℝ) (j : ℕ) : |y|^j≤Real.exp (j*|y|) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [Real.add_one_le_exp |y|]) _

theorem tilt_dom (V : Cube n → ℝ) (j : ℕ) {t s : ℝ} (hs : |t|+j≤s) (x : Cube n) :
    ‖inserted V u j t x‖≤tilt V u s x+tilt V u (-s) x := by
  have hp := Real.exp_pos (exponent V u t x)
  rw [inserted,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (show 0<tilt V u t x from hp)]
  apply (mul_le_mul_of_nonneg_right (cost_exp _ _) hp.le).trans
  rw [←Real.exp_add]
  have ht := mul_le_mul_of_nonneg_right hs (abs_nonneg (probe u x))
  have hq := le_abs_self (t*probe u x)
  rw [abs_mul] at hq
  rcases le_total 0 (probe u x) with h|h
  · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg h] at ht hq ⊢
    unfold exponent
    linarith
  · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos h] at ht hq ⊢
    unfold exponent
    linarith

theorem insert_step (V : Cube n → ℝ) (j : ℕ) (x : Cube n) (t : ℝ) :
    HasDerivAt (fun s => inserted V u j s x) (inserted V u (j+1) t x) t := by
  have he : HasDerivAt (fun s => exponent V u s x) (probe u x) t := by
    simpa only [one_mul,exponent] using
      ((hasDerivAt_id' t).mul_const (probe u x)).const_add (V x-quad x/2)
  convert he.exp.const_mul ((probe u x)^j) using 1
  unfold inserted tilt
  ring

include hv
theorem inserted_cont (j : ℕ) (t : ℝ) : Continuous (inserted V u j t) :=
  ((probe_cont u).pow j).mul (tilt_light hv u t).cont

theorem inserted_int (j : ℕ) (t : ℝ) : Integrable (inserted V u j t) :=
  ((light_int (tilt_light hv u (|t|+j))).add (light_int (tilt_light hv u (-(|t|+j))))).mono'
    (inserted_cont hv u j t).aestronglyMeasurable (ae_of_all _ (tilt_dom u V j le_rfl))

def moment (V : Cube n → ℝ) (u : Cube n) (j : ℕ) (t : ℝ) := ∫ x,inserted V u j t x

theorem moment_step (j : ℕ) (t : ℝ) :
    HasDerivAt (moment V u j) (moment V u (j+1) t) t := by
  let s := |t|+1+((j+1:ℕ):ℝ)
  have hh (r) (hr : r∈Metric.ball t 1) : |r|+((j+1:ℕ):ℝ)≤s := by
    have h := Metric.mem_ball.mp hr
    rw [Real.dist_eq] at h
    unfold s
    linarith [abs_sub_abs_le_abs_sub r t]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=inserted V u j) (F':=inserted V u (j+1)) (μ:=volume) (x₀:=t)
    (bound:=fun x => tilt V u s x+tilt V u (-s) x) zero_lt_one
    (.of_forall fun r => (inserted_cont hv u j r).aestronglyMeasurable)
    (inserted_int hv u j t) (inserted_cont hv u (j+1) t).aestronglyMeasurable
    (ae_of_all _ fun x r hr => tilt_dom u V _ (hh r hr) x)
    ((light_int (tilt_light hv u s)).add (light_int (tilt_light hv u (-s))))
    (ae_of_all _ fun x r _ => insert_step u V j x r)).2

theorem Z_step (t : ℝ) : HasDerivAt (Z V u) (moment V u 1 t) t := by
  have h : moment V u 0=Z V u := by ext; simp [moment,inserted,Z]
  rw [←h]
  exact moment_step hv u 0 t

end UV.SlabPhoton

end

/-! Turn an inequality of two source functions with second-order
contact at zero into an inequality for their second derivatives.
The comparison is non-strict and needs no uniform cubic remainder. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

theorem minimum_slope {F G : ℝ → ℝ} {c : ℝ}
    (h : ∀ t,HasDerivAt F (G t) t) (h' : HasDerivAt G c 0)
    (hz : G 0=0) (hm : ∀ t,F 0≤F t) : 0≤c := by
  by_contra! hn
  have ht := (hasDerivAt_iff_tendsto_slope.mp h').eventually (eventually_lt_nhds hn)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht)
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope F G hr
    (continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)).continuousOn (fun x _ => h x)
  have hc := hb (y:=t) (by rw [Real.dist_eq,sub_zero,abs_of_pos ht'.1];exact ht'.2)
    (show t∈({0}ᶜ : Set ℝ) from ht'.1.ne')
  rw [slope_def_field,hz,sub_zero,sub_zero] at hc
  have hp : 0≤G t := he.symm ▸ div_nonneg (sub_nonneg.mpr (hm _)) (sub_nonneg.mpr hr.le)
  exact (not_lt.mpr (div_nonneg hp ht'.1.le)) hc

theorem compare_slope {F G U W : ℝ → ℝ} {c d : ℝ}
    (hf : ∀ t,HasDerivAt F (U t) t) (hg : ∀ t,HasDerivAt G (W t) t)
    (hu : HasDerivAt U c 0) (hw : HasDerivAt W d 0)
    (hz : F 0=G 0) (hz' : U 0=W 0) (hm : ∀ t,F t≤G t) : c≤d := by
  apply sub_nonneg.mp
  refine minimum_slope (G:=fun t => W t-U t) (fun t => (hg t).fun_sub (hf t))
    (hw.fun_sub hu) (sub_eq_zero.mpr hz'.symm) (fun t => ?_)
  rw [hz,sub_self]
  exact sub_nonneg.mpr (hm t)

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)

def oppositeStep (V : Cube n → ℝ) (u : Cube n) (t : ℝ) :=
  moment V u 1 t*Z V u (-t)+Z V u t*(moment V u 1 (-t)*(-1))
def gaussianStep (V : Cube n → ℝ) (u : Cube n) (a t : ℝ) :=
  Real.exp (freePrice u t a)*(2*t*quad u/a)*Z V u 0^2

theorem price_step (a t : ℝ) :
    HasDerivAt (fun t => freePrice u t a) (2*t*quad u/a) t := by
  simpa only [freePrice,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
    ((((hasDerivAt_id' t).pow 2).mul_const (quad u)).div_const a)

theorem comparison_step (V : Cube n → ℝ) (a t : ℝ) :
    HasDerivAt (fun t => comparison V u t a) (gaussianStep V u a t) t :=
  (price_step u a t).exp.mul_const _

theorem second_price (V : Cube n → ℝ) (a : ℝ) :
    HasDerivAt (gaussianStep V u a) (2*quad u/a*Z V u 0^2) 0 := by
  have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (quad u)).div_const a)
  convert (((price_step u a 0).exp.fun_mul hd).mul_const (Z V u 0^2)) using 1
  simp [freePrice]

include hv

theorem opposite_step (t : ℝ) : HasDerivAt (twoTilts V u) (oppositeStep V u t) t :=
  (Z_step hv u t).fun_mul ((Z_step hv u (-t)).comp t (hasDerivAt_id' t).neg)

theorem second_tilt : HasDerivAt (oppositeStep V u)
    (2*(moment V u 2 0*Z V u 0-(moment V u 1 0)^2)) 0 := by
  have hm := moment_step hv u 1 0
  have hz := Z_step hv u 0
  have h₁ := (Z_step hv u (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have h₂ := (moment_step hv u 1 (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  convert (hm.fun_mul h₁).fun_add (hz.fun_mul (h₂.mul_const (-1))) using 1
  simp only [Function.comp_apply,neg_zero,Nat.reduceAdd]
  ring

end UV.SlabPhoton

end

/-! The finite-dimensional susceptibility comparison. It applies to
an arbitrary continuous bounded interaction with the stated central
second difference, even when the projected mean is nonzero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {V : Cube n → ℝ} (hv : BoundedLog V) (u : Cube n)
    {δ : ℝ} (hd : Curvature V δ)

def connected (V : Cube n → ℝ) (u : Cube n) :=
  moment V u 2 0/Z V u 0-(moment V u 1 0/Z V u 0)^2

theorem compare_zero (V : Cube n → ℝ) (a : ℝ) :
    comparison V u 0 a=twoTilts V u 0 := by simp [comparison,twoTilts,freePrice,sq]

theorem steps_zero (V : Cube n → ℝ) (a : ℝ) :
    gaussianStep V u a 0=oppositeStep V u 0 := by
  simp [gaussianStep,oppositeStep]
  ring

include hv
theorem centered_product :
    2*connected V u*(Z V u 0)^2 =
      2*(moment V u 2 0*Z V u 0-(moment V u 1 0)^2) := by
  have h := (Z_pos hv u 0).ne'
  unfold connected
  field_simp

include hd
theorem comparison_lower (hδ : 0≤δ) : quad u/(1+δ) ≤ connected V u := by
  have hi := compare_slope (comparison_step u V (1+δ)) (opposite_step hv u)
    (second_price u V _) (second_tilt hv u) (compare_zero u V _) (steps_zero u V _)
    (tilt_lower hv hd u · hδ)
  rw [←centered_product hv, mul_div_assoc] at hi
  exact le_of_mul_le_mul_left
    (le_of_mul_le_mul_right hi (sq_pos_of_pos (Z_pos hv u 0))) (by norm_num : (0:ℝ)<2)

theorem comparison_upper (hδ : δ<1) : connected V u ≤ quad u/(1-δ) := by
  have hi := compare_slope (opposite_step hv u) (comparison_step u V (1-δ))
    (second_tilt hv u) (second_price u V _) (compare_zero u V _).symm (steps_zero u V _).symm
    (tilt_upper hv hd u · hδ)
  rw [←centered_product hv, mul_div_assoc] at hi
  exact le_of_mul_le_mul_left
    (le_of_mul_le_mul_right hi (sq_pos_of_pos (Z_pos hv u 0))) (by norm_num : (0:ℝ)<2)

end UV.SlabPhoton

end

/-! The free law in the whitened coordinates, including its exact normalizing constant in every dimension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory Real
open scoped ENNReal

variable {n : ℕ}
def normal (n : ℕ) : Measure (Cube n) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
instance (n : ℕ) : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance

def amplitude (n : ℕ) := (Real.sqrt (2*Real.pi))⁻¹ ^ n

theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

theorem free_density (n : ℕ) :
    normal n = volume.withDensity
      (fun x => ENNReal.ofReal (amplitude n * Real.exp (-(quad x)/2))) := by
  let f := gaussianPDFReal 0 1
  have h0 : ∀ x, 0 ≤ f x := gaussianPDFReal_nonneg _ _
  have he (x : Cube n) : amplitude n * Real.exp (-(quad x)/2)=∏ i,f (x i) := by
    simp only [f,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,quad,
      ←Finset.sum_div,Finset.sum_neg_distrib,amplitude]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [he]
  change (∫⁻ x, ENNReal.ofReal (∏ i,f (x i)) ∂
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : ∀ i, Integrable f (volume.restrict (s i)) := fun i =>
    (integrable_gaussianPDFReal _ _).restrict
  rw [←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f:=fun _ => f) hi)
    (ae_of_all _ (fun _ => Finset.prod_nonneg fun i _ => h0 _)),
    integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => h0 x))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ h0)

theorem normal_integral (g : Cube n → ℝ) :
    (∫ x,g x ∂normal n)=amplitude n * ∫ x,g x*Real.exp (-(quad x)/2) := by
  have hc : Continuous (fun x : Cube n => amplitude n * Real.exp (-(quad x)/2)) :=
    continuous_const.mul (((quad_cont n).neg.div_const _).rexp)
  rw [free_density,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (amplitude_pos n).le (Real.exp_pos _).le),smul_eq_mul]
  ring

end UV.SlabPhoton

end

/-! Connected moments of the tilted probability. Under pullback only the finite Gaussian marginal is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

def testMoment (W Y : Ω → ℝ) (j : ℕ) := ∫ x, Y x^j*W x ∂μ

def variance (W Y : Ω → ℝ) :=
  testMoment μ W Y 2/testMoment μ W Y 0 - (testMoment μ W Y 1/testMoment μ W Y 0)^2

theorem test_at_zero (W Y : Ω → ℝ) : testMoment μ W Y 0=∫ x,W x ∂μ := by simp [testMoment]

variable {μ} {V : Cube n → ℝ} {X : Ω → Cube n} (h : MeasurePreserving X μ (normal n))
    (hv : BoundedLog V) (u : Cube n)

include h hv
theorem projected_moment (j : ℕ) :
    testMoment μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z)) j =
      amplitude n * moment V u j 0 := by
  let f := fun x => (probe u x)^j*Real.exp (V x)
  have hf : Continuous f := ((probe_cont u).pow _).mul hv.cont.rexp
  change (∫ z,f (X z) ∂μ)=_
  rw [←integral_map h.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ:=μ.map X)),h.map_eq,normal_integral]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [f,inserted,tilt,exponent,zero_mul,add_zero,mul_assoc,← Real.exp_add,
    sub_eq_add_neg,neg_div]

theorem projected_variance :
    variance μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z)) = connected V u := by
  have he : moment V u 0 0 = Z V u 0 := by simp [moment,inserted,Z]
  simp only [variance,projected_moment h hv,he,connected,
    mul_div_mul_left _ _ (amplitude_pos n).ne']

theorem projected_comparison {δ : ℝ} (hc : Curvature V δ) (hδ : 0≤δ) :
    let z := variance μ (fun z => Real.exp (V (X z))) (fun z => probe u (X z))
    quad u/(1+δ)≤z ∧ (δ<1 → z≤quad u/(1-δ)) := by
  rw [projected_variance h hv]
  exact ⟨comparison_lower hv u hc hδ,comparison_upper hv u hc⟩

end UV.SlabPhoton

end

/-! Pullback to an arbitrary finite set of independent modes. Coordinates with a vanishing projected interaction also stay in the probability measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {I : Type} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def white (I : Type) : Measure (I → ℝ) := Measure.infinitePi (fun _ : I => gaussianReal 0 1)

instance (I : Type) : IsProbabilityMeasure (white I) := by unfold white; infer_instance

def iid (I : Type) [Fintype I] : Measure (I → ℝ) := Measure.pi (fun _ : I => gaussianReal 0 1)

theorem restriction (s : Finset I) : MeasurePreserving s.restrict (white I) (iid s) :=
  ⟨Finset.measurable_restrict _,Measure.infinitePi_map_restrict _⟩

variable [Fintype I]

def relabel {J : Type} (e : I ≃ J) (x : I → ℝ) : J → ℝ := fun j => x (e.symm j)

theorem relabel_preserving {J : Type} [Fintype J] (e : I ≃ J) :
    MeasurePreserving (relabel e) (iid I) (iid J) := by
  have h := measurePreserving_piCongrLeft (fun _ : J => gaussianReal 0 1) e
  have he : relabel e = ⇑(MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e) := by
    funext x j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp [relabel,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  rw [he]
  exact h

def pairing (u x : I → ℝ) := ∑ i,u i*x i
def power (u : I → ℝ) := ∑ i,u i^2

def Between (δ M v : ℝ) := M/(1+δ)≤v ∧ (δ<1 → v≤M/(1-δ))

theorem finite_comparison {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (iid I))
    {V : (I → ℝ) → ℝ} (hc : Continuous V) (hb : ∃ C : ℝ,∀ x,V x≤C)
    {δ : ℝ} (hd : 0≤δ)
    (hv : ∀ x h, |V (x+h)+V (x-h)-2*V x|≤δ*power h) (u : I → ℝ) :
    Between δ (power u) (variance μ (fun z => Real.exp (V (X z))) (fun z => pairing u (X z))) := by
  let e := Fintype.equivFin I
  let T := relabel e.symm
  have ht : Continuous T := continuous_pi fun i => continuous_apply _
  have he (x : I → ℝ) : T (relabel e x)=x := by ext i; simp [T,relabel]
  have hr (x : Cube (Fintype.card I)) : power (T x)=quad x :=
    e.sum_comp (fun i => x i ^ 2)
  have h : BoundedLog (V ∘ T) :=
    ⟨hc.comp ht,hb.imp fun _ h x => h (T x)⟩
  have hq : Curvature (V ∘ T) δ := fun x y => by
    rw [←hr]
    exact hv (T x) (T y)
  have ha := projected_comparison ((relabel_preserving e).comp hx) h (relabel e u) hq hd
  have hu : quad (relabel e u)=power u := by rw [←hr,he]
  have hp (x : I → ℝ) : probe (relabel e u) (relabel e x) = pairing u x :=
    e.symm.sum_comp (fun i => u i*x i)
  simpa only [Between,Function.comp_apply,he,hu,hp] using ha

end UV.SlabPhoton

end

/-! A finite test of the untruncated Gaussian sample. Any injection of the observed real mode slots is allowed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I J : Type}

theorem coordinates [Fintype J] (e : J → I) (he : Function.Injective e) :
    MeasurePreserving (fun x : I → ℝ => fun j => x (e j)) (white I) (iid J) := by
  classical
  let s := Finset.univ.image e
  let f : J → s := fun j => ⟨e j,Finset.mem_image_of_mem e (Finset.mem_univ j)⟩
  let b := Equiv.ofBijective f (show Function.Bijective f by
    refine ⟨fun j k h => he (congrArg Subtype.val h),?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,rfl⟩)
  exact (relabel_preserving b.symm).comp (restriction s)

def cylinder (s : Finset I) (u : I → ℝ) (x : I → ℝ) := ∑ i∈s,u i*x i
def cost (s : Finset I) (u : I → ℝ) := ∑ i∈s,u i^2

theorem cylinder_restrict (s : Finset I) (u x : I → ℝ) :
    cylinder s u x=pairing (s.restrict u) (s.restrict x) :=
  (Finset.sum_attach s (fun i => u i*x i)).symm

theorem power_restrict (s : Finset I) (u : I → ℝ) : power (s.restrict u)=cost s u :=
  Finset.sum_attach s (fun i => u i^2)

variable {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
include hx
theorem slot_lp (i : I) : MemLp (fun x => X x i) 2 μ := by
  have hi : MeasurePreserving (fun x => X x i) μ (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (μ:=fun _ : I => gaussianReal 0 1) i).comp hx
  exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving hi

theorem cylinder_lp (s : Finset I) (u : I → ℝ) : MemLp (fun x => cylinder s u (X x)) 2 μ := by
  unfold cylinder
  exact memLp_finset_sum _ (fun i _ => (slot_lp hx i).const_mul _)

theorem slot_mean (i : I) : (∫ x,X x i ∂μ)=0 := by
  have hi : MeasurePreserving (fun x => X x i) μ (gaussianReal 0 1) :=
    (measurePreserving_eval_infinitePi (μ:=fun _ : I => gaussianReal 0 1) i).comp hx
  have h := integral_id_gaussianReal (μ:=0) (v:=1)
  rw [←hi.map_eq,integral_map hi.measurable.aemeasurable (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable] at h
  exact h

variable [IsProbabilityMeasure μ]

theorem cylinder_centered (s : Finset I) (u : I → ℝ) : (∫ x,cylinder s u (X x) ∂μ)=0 := by
  unfold cylinder
  rw [integral_finset_sum _ (fun i _ => ((slot_lp hx i).integrable (by norm_num)).const_mul _)]
  simp [integral_const_mul,slot_mean hx]

theorem energy_cylinder (s : Finset I) (u : I → ℝ) :
    (∫ x,cylinder s u (X x)^2 ∂μ) = cost s u := by
  have hv := finite_comparison ((restriction s).comp hx) (V:=fun _ => 0)
    continuous_const ⟨0,fun _ => le_rfl⟩ (le_refl 0)
    (fun x h => by simp) (s.restrict u)
  have he (x : Ω) : pairing (s.restrict u) (s.restrict (X x))=cylinder s u (X x) :=
    (cylinder_restrict ..).symm
  simp only [Function.comp_apply,he,Between,power_restrict,variance,testMoment,
    Real.exp_zero,mul_one,pow_zero,pow_one,cylinder_centered hx,integral_const,
    measureReal_univ_eq_one,one_smul,div_one,zero_pow (by decide : 2 ≠ 0),sub_zero,
    add_zero] at hv
  exact le_antisymm (hv.2 zero_lt_one) hv.1

end UV.SlabPhoton

end

/-! Cofinal projections of the carrier, spatial and polarization indices. The complete free white coordinates stay in the probability space throughout the approximation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Sample := Key → ℝ
theorem canonical : MeasurePreserving (id : Sample → Sample) (white Key) (white Key) :=
  MeasurePreserving.id _
abbrev Panel := Finset Mode × Finset Tone
def window (d : Panel) := Finset.univ.map (embed d.1 d.2)
def cut (d : Panel) (x : Sample) : Coords d.1 d.2 := fun i => x (embed d.1 d.2 i)

theorem cut_law (d : Panel) : MeasurePreserving (cut d) (white Key) (iid (Board d.1 d.2)) :=
  SlabPhoton.coordinates _ (embed d.1 d.2).injective

theorem covers : Tendsto window atTop atTop := by
  classical
  refine tendsto_atTop.mpr fun t => ?_
  let b : Panel := (t.image Prod.fst,t.image (fun i => i.2.2))
  filter_upwards [eventually_ge_atTop b] with d hd
  intro i hi
  have hm : i.1 ∈ d.1 := hd.1 (Finset.mem_image_of_mem _ hi)
  have ht : i.2.2 ∈ d.2 := hd.2 (Finset.mem_image_of_mem (fun j => j.2.2) hi)
  exact Finset.mem_map.mpr ⟨(⟨i.1,hm⟩,i.2.1,⟨i.2.2,ht⟩),Finset.mem_univ _,rfl⟩

def panels := (exists_seq_tendsto (atTop : Filter Panel)).choose
theorem exhaustive : Tendsto panels atTop atTop :=
  (exists_seq_tendsto (atTop : Filter Panel)).choose_spec

def trunc (n : ℕ) := window (panels n)
theorem trunc_limit : Tendsto trunc atTop atTop := covers.comp exhaustive

theorem cut_read {R : ℝ} (hr : 0<R) (a : ℝ) (x : Sample) (n : ℕ) {k : ℕ} (P : Path k) :
    charge (fields hr a (cut (panels n) x)) P=cylinder (trunc n) (feature hr a P) x := by
  rw [expand,cylinder,trunc,window,Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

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
  rw [sq_abs (gain R a k/freq R k),div_pow] at htt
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

/-! Exact Parseval sum in the carrier variable, followed by the exponential lattice summability for each finite polygon. No uniform pointwise bound in the polygon is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a)
theorem clock_sum (f : Signal) :
    HasSum (fun j => ⟪clockBasis j,f⟫^2) (‖f‖^2) := by
  have h := clockBasis.hasSum_inner_mul_inner f f
  rw [real_inner_self_eq_norm_sq] at h
  exact h.congr_fun fun j => by rw [real_inner_comm f,sq]

include hr ha
theorem leg_sum (w : Wind) (x y : Step) (j : Port) :
    Summable (fun k => ‖linkSource hr a w x y k j‖^2) := by
  rcases j with ⟨r,_|l⟩
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun k => vertical_le x y k R a r)
      ((tariff_sum hr ha 2 (Or.inr rfl)).mul_left _)
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun k => horizontal_le hr x y (push R w x y) k a (r,l))
    ((tariff_sum hr ha 1 (Or.inl rfl)).mul_left _)

theorem row_sum (w : Wind) (x y : Step) :
    Summable (fun i => row hr a w x y i ^2) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  have ht (k : Mode) (j : Port) := clock_sum (linkSource hr a w x y k j)
  refine ⟨fun k => (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    ⟨fun j => (ht k j).summable,(hasSum_fintype _).summable⟩,?_⟩
  have h : Summable (fun k => ∑ j, ‖linkSource hr a w x y k j‖^2) :=
    summable_sum fun j _ => leg_sum hr ha w x y j
  apply h.congr
  intro k
  have hi : Summable (fun i : Port × Tone => row hr a w x y (k,i)^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun j => (ht k j).summable,(hasSum_fintype _).summable⟩
  rw [hi.tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (ht k j).tsum_eq.symm

theorem feature_sum {k : ℕ} (P : Path k) :
    Summable (fun i => feature hr a P i ^2) := by
  let r := fun j => row hr a (P.1 j) (P.2 j) (P.2 (finRotate _ j))
  have hh : Summable (fun i => ∑ j,r j i^2) := summable_sum fun j _ => row_sum hr ha _ _ _
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => sum_square (fun j => r j i)) (hh.mul_left _)

end UV.SlabPhoton.Vacuum

end

/-! Pass from a summable sequence of mean errors to pointwise convergence on a set of full measure. We use it twice, for a jointly measurable version of a current and for the full log weight. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped ENNReal
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem summable_ae {f : ℕ → X → ℝ} (hp : ∀ n x,0≤f n x)
    (hi : ∀ n, Integrable (f n) μ) (hs : Summable fun n => ∫ x,f n x ∂μ) :
    ∀ᵐ x ∂μ,Summable (fun n => f n x) := by
  have hm (n) : AEMeasurable (fun x => ENNReal.ofReal (f n x)) μ :=
    (hi n).aemeasurable.ennreal_ofReal
  have ht : (∫⁻ x, ∑' n,ENNReal.ofReal (f n x) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (n) := ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n))
    simp_rw [←he]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with x hx
  exact (ENNReal.summable_toReal hx.ne).congr fun n => ENNReal.toReal_ofReal (hp n x)

theorem sum_errors {f : ℕ → X → ℝ} (hp : ∀ n x,0≤f n x)
    (hi : ∀ n, Integrable (f n) μ) (h : ∀ n,(∫ x,f n x ∂μ)≤(1/2:ℝ)^n) :
    ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 0) := by
  have hs := Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) h
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  exact (summable_ae hp hi hs).mono fun _ hx => hx.tendsto_atTop_zero

theorem close_sq {f : ℕ → X → ℝ} {g : X → ℝ}
    (hi : ∀ n, Integrable (fun x => (f n x-g x)^2) μ)
    (h : ∀ n,(∫ x,(f n x-g x)^2 ∂μ) ≤ (1/2:ℝ)^n) :
    ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  filter_upwards [sum_errors (fun _ _ => sq_nonneg _) hi h] with x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using hx.sqrt

theorem close_abs {f : ℕ → X → ℝ} {g : X → ℝ}
    (hi : ∀ n, Integrable (fun x => |f n x-g x|) μ)
    (h : ∀ n,(∫ x,|f n x-g x| ∂μ) ≤ (1/2:ℝ)^n) :
    ∀ᵐ x ∂μ,Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  filter_upwards [sum_errors (fun _ _ => abs_nonneg _) hi h] with x hx
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hx)

end UV.SlabPhoton.Vacuum

end

/-! A jointly measurable representative of a parameterized L² limit. We select the approximation accuracy separately at each parameter using the measurable limit of finite squared differences. This gives the correct version at each fixed polygon, with no exceptional set of polygons. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable {Z X : Type} [MeasurableSpace Z] [MeasurableSpace X]
  {μ : Measure X} [SFinite μ] {f : ℕ → Z × X → ℝ} {F : ℕ → Z → Lp ℝ 2 μ}
  {G : Z → Lp ℝ 2 μ} (hf : ∀ n,Measurable (f n))
  (he : ∀ n z, (F n z : X → ℝ) =ᵐ[μ] fun x => f n (z,x))
  (ht : ∀ z,Tendsto (fun n => F n z) atTop (𝓝 (G z)))

omit [SFinite μ] in
theorem norm_as_square {A B : Lp ℝ 2 μ} {a b : X → ℝ} (ha : (A : X → ℝ) =ᵐ[μ] a)
    (hb : (B : X → ℝ) =ᵐ[μ] b) :
    Integrable (fun x => (a x-b x)^2) μ ∧
      (∫ x,(a x-b x)^2 ∂μ) = ‖A-B‖^2 := by
  have h : (fun x => (a x-b x)^2) =ᵐ[μ] fun x => ‖(A-B) x‖^2 := by
    filter_upwards [Lp.coeFn_sub A B,ha,hb] with x hx hy hz
    rw [hx,Pi.sub_apply,hy,hz,Real.norm_eq_abs,sq_abs]
  refine ⟨((memLp_two_iff_integrable_sq_norm (Lp.memLp (A-B)).aestronglyMeasurable).mp
    (Lp.memLp (A-B))).congr h.symm,?_⟩
  rw [integral_congr_ae h,←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

include hf he ht
theorem error_meas (n : ℕ) : Measurable (fun z => ‖F n z-G z‖^2) := by
  have hh (j : ℕ) : Measurable (fun z => ‖F n z-F j z‖^2) := by
    have hh : Measurable (fun z => ∫ x,(f n (z,x)-f j (z,x))^2 ∂μ) :=
      (((hf n).sub (hf j)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    have hv (z) := (norm_as_square (he n z) (he j z)).2
    simp_rw [hv] at hh
    exact hh
  exact measurable_of_tendsto_metrizable' atTop hh
    (tendsto_pi_nhds.mpr fun z => ((tendsto_const_nhds.sub (ht z)).norm.pow 2))

theorem joint_rep :
    ∃ J : Z × X → ℝ,Measurable J ∧ ∀ z,(G z : X → ℝ) =ᵐ[μ] fun x => J (z,x) := by
  classical
  have hh (m : ℕ) (z) : ∃ n, ‖F n z-G z‖^2 < (1/2:ℝ)^m := by
    have h : Tendsto (fun n => ‖F n z-G z‖^2) atTop (𝓝 0) := by
      simpa using ((ht z).sub (tendsto_const_nhds (x:=G z))).norm.pow 2
    exact (h.eventually (gt_mem_nhds (by positivity : (0:ℝ)<(1/2:ℝ)^m))).exists
  let rank := fun (m : ℕ) z => Nat.find (hh m z)
  have hm (m) : Measurable (rank m) := measurable_find (hh m)
    (fun k => measurableSet_lt (error_meas hf he ht k) measurable_const)
  let V := fun (m : ℕ) (p : Z × X) => f (rank m p.1) p
  have hv (m) : Measurable (V m) := by
    have hu : Measurable (fun p : ℕ × (Z × X) => f p.1 p.2) :=
      measurable_from_prod_countable_right hf
    exact hu.comp (((hm m).comp measurable_fst).prodMk measurable_id)
  refine ⟨fun p => liminf (fun m => V m p) atTop,Measurable.liminf hv,fun z => ?_⟩
  have hi (m : ℕ) := norm_as_square (he (rank m z) z) (show (G z : X → ℝ) =ᵐ[μ] (G z : X → ℝ) from EventuallyEq.rfl)
  have h : ∀ᵐ x ∂μ,Tendsto (fun m => V m (z,x)) atTop (𝓝 (G z x)) :=
    close_sq (f:=fun m x => V m (z,x)) (g:=(G z : X → ℝ)) (fun m => (hi m).1)
      (fun m => (hi m).2.le.trans (Nat.find_spec (hh m z)).le)
  exact h.mono fun _ hx => hx.liminf_eq.symm

end UV.SlabPhoton.Vacuum

end

/-! The full isonormal linear probe. Square summability of the free covariance coefficients suffices for convergence in mean square. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {I : Type} {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
  (u : I → ℝ)
open scoped RealInnerProductSpace

def summand (i : I) : Lp ℝ 2 μ :=
  ((slot_lp hx i).const_mul (u i)).toLp (fun x => u i*X x i)

def isonormal : Lp ℝ 2 μ := ∑' i,summand hx u i

omit [IsProbabilityMeasure μ] in
theorem partial_ae (s : Finset I) :
    (⇑(∑ i∈s,summand hx u i)) =ᵐ[μ] fun x => cylinder s u (X x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [cylinder] using (Lp.coeFn_zero ℝ 2 μ)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have he : (summand hx u i : Ω → ℝ) =ᵐ[μ] fun x => u i*X x i :=
      MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_add (summand hx u i) (∑ j∈s,summand hx u j),he,ih] with x h₁ h₂ h₃
    rw [h₁,Pi.add_apply,h₂,h₃,cylinder,cylinder,Finset.sum_insert hi]

theorem partial_sq (s : Finset I) : ‖∑ i∈s,summand hx u i‖^2=cost s u := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,←energy_cylinder hx]
  apply integral_congr_ae
  filter_upwards [partial_ae hx u s] with x h
  rw [h,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem summand_summable (hu : Summable (fun i => u i^2)) : Summable (summand hx u) := by
  rw [summable_iff_vanishing_norm]
  intro ε he
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hu (ε^2) (by positivity)
  refine ⟨s,fun t ht => ?_⟩
  have hh := (le_abs_self _).trans_lt (hs t ht)
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((partial_sq hx u t).trans_lt hh)

theorem isonormal_sq (hu : Summable (fun i => u i^2)) :
    ‖isonormal hx u‖^2 = ∑' i,u i^2 :=
  tendsto_nhds_unique (((summand_summable hx u hu).hasSum.norm.pow 2).congr
    (partial_sq hx u)) hu.hasSum

end UV.SlabPhoton

end

/-! The unprojected Wilson current is defined on the same probability space as the free tests. Its jointly measurable version agrees in L² at every individual path, including all integer lifts. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a : ℝ} (hr : 0<R) (ha : 0<a) {k : ℕ}

def truncated (hr : 0<R) (a : ℝ) (n : ℕ) (p : Path k × Sample) :=
  cylinder (trunc n) (feature hr a p.1) p.2
def finiteCurrent (hr : 0<R) (a : ℝ) (n : ℕ) (P : Path k) : Lp ℝ 2 (white Key) :=
  ∑ i∈trunc n,summand canonical (feature hr a P) i
def fullCurrent (hr : 0<R) (a : ℝ) (P : Path k) :=
  isonormal canonical (feature hr a P)

theorem partial_meas (a : ℝ) (k n : ℕ) :
    Measurable (truncated (k:=k) hr a n) :=
  Finset.measurable_sum _ fun i _ => ((feature_meas hr a k i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

theorem finite_ae (a : ℝ) (n : ℕ) (P : Path k) :
    (finiteCurrent hr a n P : Sample → ℝ) =ᵐ[white Key] fun x => truncated hr a n (P,x) :=
  partial_ae canonical _ _

include ha
theorem current_limit (P : Path k) :
    Tendsto (fun n => finiteCurrent hr a n P) atTop (𝓝 (fullCurrent hr a P)) :=
  (summand_summable canonical _ (feature_sum hr ha P)).hasSum.comp trunc_limit

theorem joint (k : ℕ) :
    ∃ J : Path k × Sample → ℝ,Measurable J ∧
      ∀ P,(fullCurrent hr a P : Sample → ℝ) =ᵐ[white Key] fun x => J (P,x) :=
  joint_rep (F:=fun n (P : Path k) => finiteCurrent hr a n P)
    (G:=fun P => fullCurrent hr a P) (partial_meas hr a k) (finite_ae hr a) (current_limit hr ha)

def actual (hr : 0<R) (ha : 0<a) (k : ℕ) := (joint hr ha k).choose
theorem exact_meas (k : ℕ) : Measurable (actual hr ha k) := (joint hr ha k).choose_spec.1
theorem exact_ae (P : Path k) :
    (fullCurrent hr a P : Sample → ℝ) =ᵐ[white Key] fun x => actual hr ha k (P,x) :=
  (joint hr ha k).choose_spec.2 P

theorem phase_L2 (P : Path k) :
    Tendsto (fun n => ∫ x,(truncated hr a n (P,x)-actual hr ha k (P,x))^2 ∂white Key)
      atTop (𝓝 0) := by
  have he (n) := (norm_as_square (finite_ae hr a n P) (exact_ae hr ha P)).2
  simp_rw [he]
  simpa using ((current_limit hr ha P).sub (tendsto_const_nhds (x:=fullCurrent hr a P))).norm.pow 2

end UV.SlabPhoton.Vacuum

end

/-! Differentiate neither the measure nor the determinant. The exact centered second difference of the cosine has a global quadratic bound at every real charge. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {m σ g R a : ℝ}
    (hr : 0<R) (ha : 0<a) (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R)
    (L q : ℝ) (X Y : Coords s n)

def observed (hr : 0<R) (a : ℝ) (X : Coords s n) := read R (fields hr a X)
def termValue (hr : 0<R) (m σ g a q : ℝ) (X : Coords s n) (k : ℕ) :=
  realPart m σ g R q (observed hr a X k)
def projectionLog (hr : 0<R) (m σ g a L q : ℝ) (X : Coords s n) :=
  logAt m σ g R L q (observed hr a X)

theorem cosine_second (t h : ℝ) :
    |cos (t+h)+cos (t-h)-2*cos t| ≤ h^2 := by
  rw [show cos (t+h)+cos (t-h)-2*cos t=-(cos t*(2*(1-cos h))) by
    rw [cos_add,cos_sub];ring,abs_neg,abs_mul,abs_of_nonneg (show 0≤2*(1-cos h) by
      linarith [cos_le_one h])]
  apply le_trans (mul_le_of_le_one_left (by linarith [cos_le_one h]) (abs_cos_le_one t))
  linarith [one_sub_sq_div_two_le_cos (x:=h)]

theorem entry_bound (m σ g a : ℝ) (k : ℕ) (P : Path k) :
    ‖termValue hr m σ g a q (X+Y) k P+termValue hr m σ g a q (X-Y) k P-
      2*termValue hr m σ g a q X k P‖ ≤ q^2*(|signed m σ g R P| *charge (fields hr a Y) P^2) := by
  have hp : charge (fields hr a (X+Y)) P =
      charge (fields hr a X) P + charge (fields hr a Y) P := by
    simp only [expand,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have hn : charge (fields hr a (X-Y)) P =
      charge (fields hr a X) P - charge (fields hr a Y) P := by
    simp only [expand,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [termValue,realPart,observed,read,hp,hn,mul_add,mul_sub,Real.norm_eq_abs]
  rw [←mul_add,mul_left_comm 2,←mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left (cosine_second ..) (abs_nonneg _)).trans_eq (by ring)

include ha hs hg hR in
theorem variation (k : ℕ) :
    ‖contribution m σ g R L q (observed hr a (X+Y) k) +
     contribution m σ g R L q (observed hr a (X-Y) k) -
       2*contribution m σ g R L q (observed hr a X k)‖ ≤
      (q^2*(52192*total Y))*price m σ g R k := by
  let f := fun x : Coords s n => termValue hr m σ g a q x k
  have hi (x) : Integrable (f x) (words L R k) :=
    real_int hs hg hR L q (read_meas (fields hr a x) k)
  have h := marked hs hg hR L (physical_control hr ha Y) (2*k+1)
  have h₁ : Integrable (fun P => f (X+Y) P+f (X-Y) P) (words L R k) := (hi _).add (hi _)
  have h₂ : Integrable (fun P => 2*f X P) (words L R k) := (hi X).const_mul 2
  unfold contribution
  change ‖(∫ P,f (X+Y) P ∂words L R k)/_ + (∫ P,f (X-Y) P ∂words L R k)/_ -
    2*((∫ P,f X P ∂words L R k)/_)‖≤_
  rw [←mul_div_assoc,←add_div,←sub_div,←integral_add (hi _) (hi _),←integral_const_mul,
    ←integral_sub h₁ h₂]
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (h₁.sub h₂).norm
    (h.1.const_mul (q^2)) (entry_bound hr q X Y m σ g a k)).trans
  rw [integral_const_mul,mul_assoc (q^2) (52192*total Y)]
  exact mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)

end UV.SlabPhoton.Vacuum

end

/-! The finite projected log density is continuous, bounded independently of the Gaussian coordinates and has a second-difference constant independent of the projection, the slab endpoints and the torus size. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {m σ g R a : ℝ}
    (hr : 0<R) (ha : 0<a) (hs : 0<σ) (hg : 2*|g|<m) (hR : 1≤R)
    (L q : ℝ) (X Y : Coords s n)

theorem observed_cont (a : ℝ) {k : ℕ} (P : Path k) :
    Continuous (fun x : Coords s n => observed hr a x k P) := by
  simp only [observed,read,expand]
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const

include hs hg hR
theorem projected_cont (a : ℝ) :
    Continuous (projectionLog (s:=s) (n:=n) hr m σ g a L q) := by
  have hc (k : ℕ) :
      Continuous (fun x : Coords s n => contribution m σ g R L q (observed hr a x k)) := by
    apply Continuous.div_const
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun P => |signed m σ g R P|)
    · exact Eventually.of_forall fun y => (real_meas m σ g R q
        (read_meas (fields hr a y) k)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => ae_of_all _ (real_le m σ g R q (observed hr a y k))
    · exact (absolute hs hg hR L (2*k+1)).1
    exact ae_of_all _ fun P =>
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (observed_cont hr a P)))).tendsto x
  exact (continuous_tsum hc ((price_sum hs hg hR).mul_left (capacity L R))
    (fun k x => cycle_le hs hg hR L q (read_meas (fields hr a x) k))).neg

theorem projected_bound (a : ℝ) :
    |projectionLog hr m σ g a L q X| ≤ radius m σ g R L :=
  log_abs hs hg hR L q (read_meas (fields hr a X))

include ha
theorem curvature {C : ℝ} (hC : (∑' k,price m σ g R k)≤C) :
    |projectionLog hr m σ g a L q (X+Y)+projectionLog hr m σ g a L q (X-Y)-
      2*projectionLog hr m σ g a L q X| ≤ (52192*C)*q^2*total Y := by
  let c := fun x : Coords s n => fun k => contribution m σ g R L q (observed hr a x k)
  have hc (x) : Summable (c x) := series_sum hs hg hR L q (read_meas (fields hr a x))
  let d := fun k => c (X+Y) k + c (X-Y) k - 2*c X k
  have hd : Summable d := ((hc (X+Y)).add (hc (X-Y))).sub ((hc X).mul_left 2)
  have he : projectionLog hr m σ g a L q (X+Y)+projectionLog hr m σ g a L q (X-Y)-
      2*projectionLog hr m σ g a L q X = -(∑' k,d k) := by
    unfold d
    rw [((hc (X+Y)).add (hc (X-Y))).tsum_sub ((hc X).mul_left 2),
      (hc (X+Y)).tsum_add (hc (X-Y)),tsum_mul_left]
    unfold c projectionLog logAt
    ring
  rw [he,abs_neg,←Real.norm_eq_abs]
  have h := hd.norm.tsum_le_tsum (variation hr ha hs hg hR L q X Y)
    ((price_sum hs hg hR).mul_left _)
  apply (norm_tsum_le_tsum_norm hd.norm).trans
  apply h.trans
  rw [tsum_mul_left]
  have hy := total_nn Y
  exact (mul_le_mul_of_nonneg_left hC (by positivity : 0≤q^2*(52192*total Y))).trans_eq (by ring)

end UV.SlabPhoton.Vacuum

end

/-! Transfer the exact second-difference estimate to centered covariances on every cylinder contained in the projection. The convexity condition is used only for the upper bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


open scoped Classical
variable {d : Panel} {t : Finset Key} (ht : t ⊆ window d)
    {m σ g R a C : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (hC : 0≤C) (hb : (∑' k,price m σ g R k)≤C)
    (L q : ℝ) (u : Sample)

def smaller (d : Panel) (t : Finset Key) (u : Sample) : Coords d.1 d.2 :=
  fun i => if embed d.1 d.2 i ∈ t then u (embed d.1 d.2 i) else 0

def logProj (hr : 0<R) (m σ g a L q : ℝ) (n : ℕ) (x : Sample) :=
  projectionLog hr m σ g a L q (cut (panels n) x)
def weightProj (hr : 0<R) (m σ g a L q : ℝ) (n : ℕ) (x : Sample) :=
  Real.exp (logProj hr m σ g a L q n x)

include ht in
theorem retain (v : Sample) :
    (∑ i : Board d.1 d.2, if embed d.1 d.2 i∈t then v (embed d.1 d.2 i) else 0) =
      ∑ i∈t,v i := by
  let f := fun i => if i∈t then v i else 0
  have h : (∑ i∈window d,f i)=∑ i∈t,f i :=
    (Finset.sum_subset ht (fun i _ hi => if_neg hi)).symm
  rw [window,Finset.sum_map] at h
  exact h.trans (Finset.sum_congr rfl fun i hi => if_pos hi)

include ht in
theorem retain_power : power (smaller d t u)=SlabPhoton.cost t u := by
  simpa only [smaller,power,ite_pow,zero_pow (show 2≠0 by decide),SlabPhoton.cost]
    using retain ht (fun i => u i^2)

include ht in
theorem retain_read (x : Sample) :
    pairing (smaller d t u) (cut d x)=cylinder t u x := by
  simpa only [pairing,smaller,cut,ite_mul,zero_mul,cylinder]
    using retain ht (fun i => u i*x i)

include ha hs hg hR hC hb in
theorem gaussian_cut (t : Finset Key) (n : ℕ) (hc : t ⊆ trunc n) :
    Between (52192*C*q^2) (SlabPhoton.cost t u)
      (variance (white Key) (weightProj hr m σ g a L q n) (cylinder t u)) := by
  have h := finite_comparison (cut_law (panels n)) (projected_cont hr hs hg hR L q a)
    ⟨_,fun x => (le_abs_self _).trans (projected_bound hr hs hg hR L q x a)⟩
    (by positivity : 0≤52192*C*q^2) (fun x y => curvature hr ha hs hg hR L q x y hb)
    (smaller (panels n) t u)
  change t ⊆ window (panels n) at hc
  simp_rw [retain_power hc u,retain_read hc u] at h
  exact h

end UV.SlabPhoton.Vacuum

end

/-! Observable versions and boundedness of the real closed-word logarithm for the full free sample and for each projection. The absolute word estimate depends only on the matter parameters and the volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev View := ∀ k : ℕ,Path k × Sample → ℝ
def good (V : View) := ∀ k,Measurable (V k)
def atSample (V : View) (x : Sample) : Lines := fun k P => V k (P,x)
def view (V : View) (m σ g R L q : ℝ) (x : Sample) := logAt m σ g R L q (atSample V x)
def seriesTerm (V : View) (m σ g R L q : ℝ) (k : ℕ) (x : Sample) :=
  contribution m σ g R L q (atSample V x k)
def limited {R : ℝ} (hr : 0<R) (a : ℝ) (n : ℕ) : View := fun _ => truncated hr a n
def matter {R a : ℝ} (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (x : Sample) :=
  exp (view (actual hr ha) m σ g R L q x)

variable {V : View} (hv : good V)
    {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)

theorem limited_good (a : ℝ) (n : ℕ) : good (limited hr a n) :=
  fun k => partial_meas hr a k n

theorem restore (m σ g a : ℝ) (n : ℕ) (x : Sample) :
    view (limited hr a n) m σ g R L q x = logProj hr m σ g a L q n x := by
  have he : atSample (limited hr a n) x = observed hr a (cut (panels n) x) := by
    funext k P
    exact (cut_read hr a x n P).symm
  rw [view,he];rfl

include hv
theorem at_meas (x : Sample) : phases (atSample V x) :=
  fun k => (hv k).comp (measurable_id.prodMk measurable_const)

theorem term_meas (m σ g R : ℝ) (k : ℕ) : Measurable (seriesTerm V m σ g R L q k) := by
  have hm : Measurable (fun p : Path k × Sample =>
      signed m σ g R p.1 * cos (q * V k p)) :=
    ((signed_meas m σ g R _).comp measurable_fst).mul ((measurable_const.mul (hv k)).cos)
  exact (hm.stronglyMeasurable.integral_prod_left' (μ:=words L R k)).measurable.div_const _

include hs hg hR
theorem view_meas : Measurable (view V m σ g R L q) := by
  apply Measurable.neg
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (f:=fun s x => ∑ i∈s,seriesTerm V m σ g R L q i x)
    (fun s => Finset.measurable_sum _ fun i _ => term_meas hv L q m σ g R i)
  exact tendsto_pi_nhds.mpr fun x => (series_sum hs hg hR L q (at_meas hv x)).hasSum

theorem view_bound (x : Sample) :
    |view V m σ g R L q x| ≤ radius m σ g R L :=
  log_abs hs hg hR L q (at_meas hv x)

theorem view_int : Integrable (view V m σ g R L q) (white Key) :=
  (integrable_const _).mono' (view_meas hv hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (view_bound hv hs hg hR L q x))

theorem term_bound (k : ℕ) (x : Sample) :
    ‖seriesTerm V m σ g R L q k x‖ ≤ capacity L R * price m σ g R k :=
  cycle_le hs hg hR L q (at_meas hv x k)

theorem term_int (k : ℕ) : Integrable (seriesTerm V m σ g R L q k) (white Key) :=
  (integrable_const _).mono' (term_meas hv L q m σ g R k).aestronglyMeasurable
    (ae_of_all _ (term_bound hv hs hg hR L q k))

end UV.SlabPhoton.Vacuum

end

/-! Convergence of the phases in Gaussian mean. A bound by two remains available independently of both the lift and the word length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


theorem cosine_lip (q u v : ℝ) :
    |cos (q*u)-cos (q*v)| ≤ |q| * |u-v| := by
  let b := (q*u+q*v)/2
  let c := q*(u-v)/2
  have h : cos (q*u)-cos (q*v) = -(2*sin b*sin c) := by
    rw [show q*u=b+c by unfold b c;ring,show q*v=b-c by unfold b c;ring,
      Real.cos_add,Real.cos_sub]
    ring
  rw [h,abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤2)
    (abs_sin_le_one b)) (abs_sin_le_abs (x:=c)) (abs_nonneg _) (by norm_num))
  rw [show c=q*(u-v)/2 from rfl,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem mean_norm {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hi : Integrable (fun x => f x ^2) μ) :
    (∫ x,|f x| ∂μ) ≤ √(∫ x,f x^2 ∂μ) := by
  have hh := weighted (k:=fun _ : X => (1:ℝ)) (f:=fun x => |f x|)
    (integrable_const (μ:=μ) _) (by simpa only [abs_one,one_mul,sq_abs] using hi)
  simp [integral_const,measureReal_def] at hh
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hh)

variable {R a : ℝ} (hr : 0<R) (ha : 0<a) (q : ℝ) {k : ℕ} (P : Path k)

def oscillation (hr : 0<R) (ha : 0<a) (q : ℝ) (n : ℕ) (P : Path k) (x : Sample) :=
  |cos (q*truncated hr a n (P,x))-cos (q*actual hr ha k (P,x))|

theorem osc_meas (k n : ℕ) :
    Measurable (Function.uncurry (oscillation (k:=k) hr ha q n)) :=
  ((measurable_const.mul (partial_meas hr a k n)).cos.sub
    (measurable_const.mul (exact_meas hr ha k)).cos).abs

theorem osc_bound (n : ℕ) (x : Sample) : |oscillation hr ha q n P x|≤2 := by
  rw [oscillation,abs_abs]
  exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans_eq
    (by norm_num))

theorem osc_int (n : ℕ) : Integrable (oscillation hr ha q n P) (white Key) :=
  (integrable_const 2).mono' ((osc_meas hr ha q k n).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (osc_bound hr ha q P n x))

theorem osc_limit :
    Tendsto (fun n => ∫ x,oscillation hr ha q n P x ∂white Key) atTop (𝓝 0) := by
  have h := (phase_L2 hr ha P).sqrt.const_mul |q|
  rw [Real.sqrt_zero,mul_zero] at h
  apply squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) _ h
  intro n
  let f := fun x => truncated hr a n (P,x)-actual hr ha k (P,x)
  have hi : Integrable (fun x => f x ^2) (white Key) :=
    (norm_as_square (finite_ae hr a n P) (exact_ae hr ha P)).1
  have hm : Measurable f := ((partial_meas hr a k n).sub (exact_meas hr ha k)).comp
    (measurable_const.prodMk measurable_id)
  have hf := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable
    (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mean_norm hi) (abs_nonneg q))
  rw [←integral_const_mul]
  exact integral_mono (osc_int hr ha q P n) (hf.abs.const_mul _) (fun _ => cosine_lip ..)

end UV.SlabPhoton.Vacuum

end

/-! For each word, take the mean over white coordinates of the absolute error. Tonelli and the integrable signed-path envelope reduce this bound to pointwise convergence on each lifted polygon. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ) (k : ℕ)

def discrepancy (hr : 0<R) (ha : 0<a) (m σ g q : ℝ) (k n : ℕ) (P : Path k) (x : Sample) :=
  |signed m σ g R P| * oscillation hr ha q n P x

theorem disc_meas (m σ g : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (discrepancy hr ha m σ g q k n)) :=
  ((signed_meas m σ g R _).abs.comp measurable_fst).mul (osc_meas hr ha q k n)

theorem disc_nn (m σ g : ℝ) (n : ℕ) (P : Path k) (x : Sample) :
    0≤discrepancy hr ha m σ g q k n P x := mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem disc_le (m σ g : ℝ) (n : ℕ) (P : Path k) (x : Sample) :
    ‖discrepancy hr ha m σ g q k n P x‖ ≤ |signed m σ g R P| * 2 := by
  rw [discrepancy,norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (osc_bound ..) (abs_nonneg _)

include hs hg hR
theorem disc_int (n : ℕ) :
    Integrable (Function.uncurry (discrepancy hr ha m σ g q k n))
      ((words L R k).prod (white Key)) :=
  (((absolute hs hg hR L (2*k+1)).1.mul_const 2).comp_fst _).mono'
    (disc_meas hr ha q k m σ g n).aestronglyMeasurable (ae_of_all _ fun _ => disc_le ..)

theorem disc_limit :
    Tendsto (fun n => ∫ x,∫ P,discrepancy hr ha m σ g q k n P x ∂words L R k ∂white Key)
      atTop (𝓝 0) := by
  have he (n) := integral_integral_swap (f:=discrepancy hr ha m σ g q k n)
    (disc_int hr ha hs hg hR L q k n)
  simp_rw [←he]
  rw [show (0:ℝ)=(∫ _ : Path k,(0:ℝ) ∂words L R k) by simp]
  apply tendsto_integral_of_dominated_convergence (fun P => |signed m σ g R P| * 2)
  · exact fun n => (disc_int hr ha hs hg hR L q k n).integral_prod_left.aestronglyMeasurable
  · exact (absolute hs hg hR L (2*k+1)).1.mul_const _
  · intro n
    apply ae_of_all
    intro P
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const
      (ae_of_all (white Key) (disc_le hr ha q k m σ g n P))
  apply ae_of_all
  intro P
  simp only [discrepancy,integral_const_mul]
  simpa only [mul_zero] using (osc_limit hr ha q P).const_mul |signed m σ g R P|

end UV.SlabPhoton.Vacuum

end

/-! Removing projections in one closed word in L¹ of the white noise. The weight remains at its original finite charge and includes every winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ) (k : ℕ)

def gap (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (n k : ℕ) (x : Sample) :=
  seriesTerm (limited hr a n) m σ g R L q k x - seriesTerm (actual hr ha) m σ g R L q k x

include hs hg hR
theorem gap_int (n : ℕ) : Integrable (gap hr ha m σ g L q n k) (white Key) :=
  (term_int (limited_good hr a n) hs hg hR L q k).sub
    (term_int (exact_meas hr ha) hs hg hR L q k)

theorem gap_le (n : ℕ) (x : Sample) :
    ‖gap hr ha m σ g L q n k x‖ ≤ 2*capacity L R * price m σ g R k := by
  unfold gap
  apply (norm_sub_le ..).trans
  rw [mul_assoc,two_mul]
  exact add_le_add (term_bound (limited_good hr a n) hs hg hR L q k x)
    (term_bound (exact_meas hr ha) hs hg hR L q k x)

theorem gap_limit :
    Tendsto (fun n => ∫ x,‖gap hr ha m σ g L q n k x‖ ∂white Key) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _
    (disc_limit hr ha hs hg hR L q k)
  intro n
  apply integral_mono (gap_int hr ha hs hg hR L q k n).norm
    (disc_int hr ha hs hg hR L q k n).integral_prod_right
  intro x
  let u := atSample (limited hr a n) x k
  let v := atSample (actual hr ha) x k
  have hu : Measurable u := at_meas (limited_good hr a n) x k
  have hv : Measurable v := at_meas (exact_meas hr ha) x k
  change ‖contribution m σ g R L q u-contribution m σ g R L q v‖≤_
  rw [contribution,contribution,←sub_div,←integral_sub (real_int hs hg hR L q hu)
    (real_int hs hg hR L q hv)]
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  apply ae_of_all
  intro P
  change ‖realPart m σ g R q u P-realPart m σ g R q v P‖=discrepancy hr ha m σ g q k n P x
  simp only [realPart,←mul_sub,Real.norm_eq_abs,abs_mul]
  rfl

end UV.SlabPhoton.Vacuum

end

/-! An L¹ limit of uniformly summable real series, derived from the finite-word L¹ limits on the same probability space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {b : ℕ → ℝ} {f : ℕ → ℕ → X → ℝ} (hb : Summable b)
    (hi : ∀ n k,Integrable (f n k) μ) (hf : ∀ n k x,‖f n k x‖≤b k)

include hb hi hf in
theorem interchange (ht : ∀ k,Tendsto (fun n => ∫ x,‖f n k x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖∑' k,f n k x‖ ∂μ) atTop (𝓝 0) := by
  have hp (n k) : ‖∫ x, ‖f n k x‖ ∂μ‖ ≤ b k := by
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_mono (hi n k).norm (integrable_const _) (hf n k)).trans_eq
      (by simp [integral_const,measureReal_def])
  have h := tendsto_tsum_of_dominated_convergence (f:=fun n k => ∫ x,‖f n k x‖ ∂μ)
    (g:=fun _ => 0) hb ht (Eventually.of_forall hp)
  rw [tsum_zero] at h
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ h
  intro n
  let v := fun k x => ‖f n k x‖
  have hv (x) : Summable (fun k => v k x) := hb.of_norm_bounded
    (fun k => by rw [show v k x=‖f n k x‖ from rfl,norm_norm];exact hf ..)
  have hv' : Summable (fun k => ∫ x, ‖v k x‖ ∂μ) := by
    simp only [v,norm_norm]
    exact hb.of_norm_bounded (hp n)
  rw [integral_tsum_of_summable_integral_norm (F:=v) (fun k => (hi n k).norm) hv']
  have hm : AEStronglyMeasurable (fun x => ∑' k,v k x) μ :=
    aestronglyMeasurable_of_tendsto_ae (f:=fun s x => ∑ i∈s,v i x)
      (atTop : Filter (Finset ℕ)) (fun s => (integrable_finset_sum _ fun i _ =>
        (hi n i).norm).aestronglyMeasurable) (ae_of_all _ fun x => (hv x).hasSum)
  have hu : Integrable (fun x => ∑' k,v k x) μ :=
    (integrable_const _).mono' hm (ae_of_all _ fun x =>
      (norm_tsum_le_tsum_norm (hv x).norm).trans ((hv x).norm.tsum_le_tsum
        (fun k => by rw [show v k x=‖f n k x‖ from rfl,norm_norm];exact hf ..) hb))
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hu
    (ae_of_all _ fun x => norm_tsum_le_tsum_norm (hv x))

end UV.SlabPhoton.Vacuum

end

/-! All polygons and the Gaussian expectation. The convergent path prices allow the entire logarithm to pass to the limit in L¹. One common cofinal subsequence suffices for the weight and every test. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)

include hs hg hR
theorem log_L1 :
    Tendsto (fun n => ∫ x,|logProj hr m σ g a L q n x -
      view (actual hr ha) m σ g R L q x| ∂white Key) atTop (𝓝 0) := by
  have he (n : ℕ) (x : Sample) :
      |logProj hr m σ g a L q n x-view (actual hr ha) m σ g R L q x|=
        ‖∑' k,gap hr ha m σ g L q n k x‖ := by
    have h (V : View) (hv : good V) : Summable (fun k => seriesTerm V m σ g R L q k x) :=
      series_sum hs hg hR L q (at_meas hv x)
    rw [←restore hr L q m σ g a n x,Real.norm_eq_abs]
    unfold gap
    rw [(h _ (limited_good hr a n)).tsum_sub (h _ (exact_meas hr ha))]
    unfold view logAt seriesTerm
    rw [show ∀ a b : ℝ,-a - -b=-(a-b) from fun a b => by ring,abs_neg]
  simp_rw [he]
  exact interchange ((price_sum hs hg hR).mul_left (2*capacity L R))
    (fun n k => gap_int hr ha hs hg hR L q k n)
    (fun n k => gap_le hr ha hs hg hR L q k n)
    (gap_limit hr ha hs hg hR L q)

theorem weight_limit_ae :
    ∃ u : ℕ → ℕ,Tendsto u atTop atTop ∧
      ∀ᵐ x ∂white Key,Tendsto (fun i => weightProj hr m σ g a L q (u i) x)
        atTop (𝓝 (matter hr ha m σ g L q x)) := by
  have hs' (i : ℕ) : ∃ n, i≤n ∧
      (∫ x,|logProj hr m σ g a L q n x-view (actual hr ha) m σ g R L q x| ∂white Key)
        ≤ (1/2:ℝ)^i := by
    apply Eventually.exists (f:=atTop)
    exact (eventually_ge_atTop i).and
      ((log_L1 hr ha hs hg hR L q).eventually (ge_mem_nhds (by positivity)))
  choose u hu hv using hs'
  refine ⟨u,tendsto_atTop_mono hu tendsto_id,?_⟩
  have hi (n) : Integrable (logProj hr m σ g a L q n) (white Key) := by
    rw [←show view (limited hr a n) m σ g R L q = logProj hr m σ g a L q n from
      funext (restore hr L q m σ g a n)]
    exact view_int (limited_good hr a n) hs hg hR L q
  have h := close_abs (f:=fun i => logProj hr m σ g a L q (u i))
    (g:=view (actual hr ha) m σ g R L q)
    (fun i => ((hi (u i)).sub (view_int (exact_meas hr ha) hs hg hR L q)).abs) hv
  exact h.mono fun _ hx => hx.rexp

end UV.SlabPhoton.Vacuum

end

/-! Removing the projections for a fixed physical test. No assumption on the one-point function. The normalization and both moments are taken through the same limit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]

omit [l.IsCountablyGenerated] in
theorem between_limit {δ : ℝ} {M v : α → ℝ} {b c : ℝ}
    (hb : Tendsto M l (𝓝 b)) (hc : Tendsto v l (𝓝 c))
    (h : ∀ᶠ i in l,Between δ (M i) (v i)) : Between δ b c :=
  ⟨le_of_tendsto_of_tendsto (hb.div_const _) hc (h.mono fun _ hi => hi.1),
    fun hd => le_of_tendsto_of_tendsto hc (hb.div_const _) (h.mono fun _ hi => hi.2 hd)⟩

omit [IsProbabilityMeasure μ] [l.NeBot] in
theorem weight_limit {W : α → Ω → ℝ} {w Y : Ω → ℝ}
    (hy : ∀ j : ℕ,j≤2 → Integrable (fun x => Y x^j) μ)
    {C : ℝ} (hw : ∀ i,AEStronglyMeasurable (W i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖W i x‖≤C) (hp : (∫ x,w x ∂μ)≠0)
    (he : ∀ᵐ x ∂μ,Tendsto (fun i => W i x) l (𝓝 (w x))) :
    Tendsto (fun i => variance μ (W i) Y) l (𝓝 (variance μ w Y)) := by
  have h (j : ℕ) (hj : j≤2) :
      Tendsto (fun i => testMoment μ (W i) Y j) l (𝓝 (testMoment μ w Y j)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖Y x ^ j‖*C)
      (Eventually.of_forall fun i => (hy j hj).aestronglyMeasurable.mul (hw i))
      _ ((hy j hj).norm.mul_const C)
    · exact he.mono fun x hx => tendsto_const_nhds.mul hx
    exact Eventually.of_forall fun i => (hb i).mono fun x hx =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hz : testMoment μ w Y 0≠0 := by rwa [test_at_zero]
  exact ((h 2 le_rfl).div (h 0 (by decide)) hz).sub
    (((h 1 (by decide)).div (h 0 (by decide)) hz).pow 2)

theorem normed_weight {w : Ω → ℝ} (hi : Integrable w μ) (hp : ∀ᵐ x ∂μ, 1 ≤ w x) :
    (∫ x,w x ∂μ) ≠ 0 := by
  have h := integral_mono_ae (integrable_const 1) hi hp
  exact ne_of_gt ((show (0:ℝ)<∫ _ : Ω,(1:ℝ) ∂μ by simp).trans_le h)

end UV.SlabPhoton

end

/-! Continuity of the connected covariance in the free L² norm for bounded weights. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ℝ} {C : ℝ} (hw : AEStronglyMeasurable W μ)
    (hb : ∀ᵐ x ∂μ, ‖W x‖≤C)

omit [IsProbabilityMeasure μ] in
theorem variance_ae (W : Ω → ℝ) {Y Z : Ω → ℝ} (h : Y=ᵐ[μ] Z) :
    variance μ W Y=variance μ W Z := by
  have he (j : ℕ) : testMoment μ W Y j=testMoment μ W Z j :=
    integral_congr_ae (h.mono fun _ hh => by simp only [hh])
  simp only [variance,he]

include hw hb
omit [IsProbabilityMeasure μ] in
theorem multiply_lp (Y : Lp ℝ 2 μ) : MemLp (fun x => W x*Y x) 2 μ := by
  apply MemLp.of_le_mul (c:=C) (Lp.memLp Y) (hw.mul (Lp.aestronglyMeasurable _))
  exact hb.mono fun x hx => (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def multiply (Y : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (multiply_lp hw hb Y).toLp (fun x => W x*Y x)

omit [IsProbabilityMeasure μ] in
theorem multiply_ae (Y : Lp ℝ 2 μ) :
    (multiply hw hb Y : Ω → ℝ) =ᵐ[μ] (fun x => W x*Y x) :=
  (multiply_lp hw hb Y).coeFn_toLp

omit [IsProbabilityMeasure μ] in
theorem multiply_cont : Continuous (multiply hw hb) := by
  refine (LipschitzWith.of_dist_le_mul (K:=⟨max C 0,le_max_right _ _⟩) (f:=multiply hw hb) ?_).continuous
  intro X Y
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb,multiply_ae hw hb X,multiply_ae hw hb Y,
    Lp.coeFn_sub (multiply hw hb X) (multiply hw hb Y),Lp.coeFn_sub X Y] with x h h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂,←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (norm_nonneg _)

theorem variance_cont : Continuous (fun Y : Lp ℝ 2 μ => variance μ W Y) := by
  let U := (MemLp.of_bound (p:=2) hw C hb).toLp W
  have he (Y : Lp ℝ 2 μ) :
      variance μ W Y = ⟪Y,multiply hw hb Y⟫/(∫ x,W x ∂μ) -
        (⟪Y,U⟫/(∫ x,W x ∂μ))^2 := by
    have h₁ : testMoment μ W Y 1=⟪Y,U⟫ := by
      rw [L2.inner_def,testMoment]
      apply integral_congr_ae
      filter_upwards [(MemLp.of_bound (p:=2) hw C hb).coeFn_toLp] with x h
      simp [U,h,RCLike.inner_apply,mul_comm]
    have h₂ : testMoment μ W Y 2=⟪Y,multiply hw hb Y⟫ := by
      rw [L2.inner_def,testMoment]
      apply integral_congr_ae
      filter_upwards [multiply_ae hw hb Y] with x h
      simp [h,RCLike.inner_apply]
      ring
    rw [variance,h₁,h₂,test_at_zero]
  simp_rw [he]
  exact ((continuous_id.inner (𝕜:=ℝ) (multiply_cont hw hb)).div_const _).sub
    (((continuous_id.inner (𝕜:=ℝ) continuous_const).div_const _).pow 2)

end UV.SlabPhoton

end

/-! Extension of a uniform covariance estimate on cylinder tests to all linear probes of finite free covariance. The weight stays fixed in the L² extension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type} {X : Ω → I → ℝ} (hx : MeasurePreserving X μ (white I))
    {W : Ω → ℝ} {C δ : ℝ} (hw : AEStronglyMeasurable W μ)
    (hb : ∀ᵐ x ∂μ, ‖W x‖≤C)

include hw hb in
theorem comparison_closure {u : I → ℝ} (hu : Summable (fun i => u i^2))
    (h : ∀ s, Between δ (cost s u) (variance μ W (fun x => cylinder s u (X x)))) :
    Between δ (∑' i,u i^2) (variance μ W (isonormal hx u)) := by
  apply between_limit hu.hasSum
    (((variance_cont hw hb).tendsto (isonormal hx u)).comp (summand_summable hx u hu).hasSum)
  refine Eventually.of_forall fun s => ?_
  change Between δ (cost s u) (variance μ W (∑ i∈s,summand hx u i : Lp ℝ 2 μ))
  rw [variance_ae W (partial_ae hx u s)]
  exact h s

theorem moments_le_two {Y : Ω → ℝ} (h : MemLp Y 2 μ) :
    ∀ j : ℕ, j≤2 → Integrable (fun x => Y x^j) μ := by
  intro j hj
  interval_cases j
  · simp
  · simpa using h.integrable (by norm_num)
  simp_rw [sq]
  exact h.integrable_mul h

variable {α : Type*} {l : Filter α} [l.NeBot] [l.IsCountablyGenerated]

include hx in
theorem cut_test {W' : α → Ω → ℝ} (h' : ∀ i,AEStronglyMeasurable (W' i) μ)
    (b' : ∀ i, ∀ᵐ x ∂μ, ‖W' i x‖≤C)
    (hp : (∫ x,W x ∂μ) ≠ 0)
    (he : ∀ᵐ x ∂μ,Tendsto (fun i => W' i x) l (𝓝 (W x)))
    (s : Finset I) (u : I → ℝ)
    (h : ∀ᶠ i in l, Between δ (cost s u) (variance μ (W' i) (fun x => cylinder s u (X x)))) :
    Between δ (cost s u) (variance μ W (fun x => cylinder s u (X x))) :=
  between_limit tendsto_const_nhds
    (weight_limit (moments_le_two (cylinder_lp hx s u)) h' b' hp he) h

end UV.SlabPhoton

end

/-! Comparison at full resolution on every test of finite free variance. Normalize by the positive vacuum amplitude and keep the subtraction of the one-point function in both inequalities. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a C : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (hC : 0≤C) (hb : (∑' k,price m σ g R k)≤C)
    (L q : ℝ)

def measured (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (u : Sample) :=
  variance (white Key) (matter hr ha m σ g L q) (isonormal canonical u)
def standard (u : Sample) := ∑' i,u i ^ 2

include hs hg hR
theorem matter_meas : Measurable (matter hr ha m σ g L q) :=
  (view_meas (exact_meas hr ha) hs hg hR L q).exp

theorem dominated (x : Sample) :
    ‖matter hr ha m σ g L q x‖ ≤ exp (radius m σ g R L) := by
  rw [matter,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self _).trans (view_bound (exact_meas hr ha) hs hg hR L q x))

theorem amplitude : 0 < ∫ x,matter hr ha m σ g L q x ∂white Key :=
  integral_exp_pos (f:=view (actual hr ha) m σ g R L q)
    ((integrable_const _).mono' (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
      (ae_of_all _ (dominated hr ha hs hg hR L q)))

theorem projected_meas (a : ℝ) (n : ℕ) :
    Measurable (weightProj hr m σ g a L q n) := by
  have h := (view_meas (limited_good hr a n) hs hg hR L q).exp
  simp_rw [restore] at h
  exact h

theorem projected_dom (a : ℝ) (n : ℕ) (x : Sample) :
    ‖weightProj hr m σ g a L q n x‖ ≤ exp (radius m σ g R L) := by
  rw [weightProj,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr ((le_abs_self _).trans
    (projected_bound hr hs hg hR L q (cut (panels n) x) a))

include hC hb
theorem fixed (u : Sample) (s : Finset Key) :
    Between (52192*C*q^2) (SlabPhoton.cost s u)
      (variance (white Key) (matter hr ha m σ g L q) (cylinder s u)) := by
  obtain ⟨r,h₁,h₂⟩ := weight_limit_ae hr ha hs hg hR L q
  apply cut_test canonical
    (fun i => (projected_meas hr hs hg hR L q a (r i)).aestronglyMeasurable)
    (fun i => ae_of_all _ (projected_dom hr hs hg hR L q a (r i)))
    (amplitude hr ha hs hg hR L q).ne' h₂ s u
  filter_upwards [(trunc_limit.comp h₁).eventually (eventually_ge_atTop s)] with i hi
  exact gaussian_cut hr ha hs hg hR hC hb L q u s (r i) hi

theorem exact_between (u : Sample) (hu : Summable fun i => u i ^ 2) :
    Between (52192*C*q^2) (standard u) (measured hr ha m σ g L q u) :=
  comparison_closure canonical (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ (dominated hr ha hs hg hR L q)) hu (fixed hr ha hs hg hR hC hb L q u)

end UV.SlabPhoton.Vacuum

end

/-! The unsampled transverse covariance at a nonzero spatial frequency. The time variable ranges over the full carrier line. There is no periodic carrier identification or finite-time cut in the free Green kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {κ : ℝ} (hk : 0<κ) {f : ℝ → ℝ} (hf : Integrable f)

def smearing (hk : 0<κ) (f : ℝ → ℝ) : Signal := ∫ t,f t • source hk t
def maxwellKernel (κ t u : ℝ) := exp (-κ*|t-u|)/(2*κ)
def quadratic (κ : ℝ) (f : ℝ → ℝ) :=
  ∫ t, f t * (∫ u,f u * maxwellKernel κ t u)

include hf
theorem smearing_int : Integrable (fun t => f t • source hk t) := by
  apply (hf.norm.mul_const ‖source hk 0‖).mono'
    (hf.aestronglyMeasurable.smul (source_cont hk).aestronglyMeasurable)
  apply ae_of_all
  intro t
  have hn : ‖source hk t‖=‖source hk 0‖ := by
    have h : ‖source hk t‖^2=‖source hk 0‖^2 := by rw [source_sq,source_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [norm_smul,hn]

theorem smearing_inner (X : Signal) :
    ⟪X,smearing hk f⟫=∫ t,f t * ⟪X,source hk t⟫ := by
  have h := (innerSL ℝ X).integral_comp_comm (smearing_int hk hf)
  simp only [innerSL_apply,real_inner_smul_right] at h
  exact h.symm

theorem component_int (X : Signal) :
    Integrable (fun t => f t * ⟪X,source hk t⟫) := by
  have h := (innerSL ℝ X).integrable_comp (smearing_int hk hf)
  simpa only [Function.comp_def,innerSL_apply,real_inner_smul_right] using h

theorem green_norm : ‖smearing hk f‖^2 = quadratic κ f := by
  rw [←real_inner_self_eq_norm_sq,smearing_inner hk hf,quadratic]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [real_inner_comm,smearing_inner hk hf]
  simp only [green,maxwellKernel]

end UV.SlabPhoton.Vacuum

end

/-! The Maxwell quadratic form in real Fourier coordinates. Each test consumes only transverse ports. The two real quadratures at each signed momentum use the unsampled full-line kernel. Summability is the finite-free-variance condition. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Test := Mode → Ray → ℝ → ℝ

def modeForm (R : ℝ) (f : Test) (k : Mode) := ∑ d,quadratic (freq R k) (f k d)
def maxwell (R : ℝ) (f : Test) := ∑' k,modeForm R f k
structure Admissible (R : ℝ) (f : Test) : Prop where
  integrable : ∀ k d,Integrable (f k d)
  finite : Summable (modeForm R f)

variable {R : ℝ} (hr : 0<R) {f : Test}
def probeSource (hr : 0<R) (f : Test) (k : Mode) (j : Port) : Signal :=
  match j.2 with
  | none => 0
  | some l => smearing (freq_pos hr k) (f k (j.1,l))
def coefficients (hr : 0<R) (f : Test) (i : Key) :=
  ⟪clockBasis i.2.2,probeSource hr f i.1 i.2.1⟫

theorem no_scalar_test (f : Test) (k : Mode) (r : Bool) (j : Tone) :
    coefficients hr f (k,scalar r,j)=0 := by
  simp [coefficients,probeSource,scalar]

theorem slot_price (f : Test) (k : Mode) :
    HasSum (fun i : Port × Tone => coefficients hr f (k,i)^2)
      (∑ j, ‖probeSource hr f k j‖^2) := by
  have ht (j : Port) := clock_sum (probeSource hr f k j)
  have hs : Summable (fun i : Port × Tone => coefficients hr f (k,i)^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun j => (ht j).summable,(hasSum_fintype _).summable⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod,tsum_fintype]
  exact Finset.sum_congr rfl fun j _ => (ht j).tsum_eq

variable (hf : Admissible R f)
include hf
theorem slot_form (k : Mode) :
    (∑ j, ‖probeSource hr f k j‖^2)=modeForm R f k := by
  rw [port_sum]
  simp only [scalar,ray,probeSource,norm_zero,zero_pow (show 2≠0 by decide),
    Finset.sum_const_zero,zero_add,modeForm]
  exact Finset.sum_congr rfl fun j _ => green_norm (freq_pos hr k) (hf.integrable k j)

theorem maxwell_sum :
    HasSum (fun i => coefficients hr f i^2) (maxwell R f) := by
  have he (k : Mode) :
      (∑' i : Port × Tone,coefficients hr f (k,i)^2)=modeForm R f k :=
    (slot_price hr f k).tsum_eq.trans (slot_form hr hf k)
  have hs : Summable (fun i => coefficients hr f i^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun k => (slot_price hr f k).summable,hf.finite.congr fun k => (he k).symm⟩
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod]
  exact tsum_congr he

theorem unsampled :
    ‖isonormal canonical (coefficients hr f)‖^2=maxwell R f :=
  (isonormal_sq canonical _ (maxwell_sum hr hf).summable).trans (maxwell_sum hr hf).tsum_eq

end UV.SlabPhoton.Vacuum

end

/-! Ordinary test fields on the physical cell. Compute their normalized real Fourier coefficients with the actual projected unit axes. On a transverse coefficient the projection acts identically. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev FieldTest := ℝ → Spatial → Spatial

def transform (R : ℝ) (F : FieldTest) (k : Mode) (r : Bool) (t : ℝ) :=
  unitMass R • ∫ x,part r (harmonic R k x) • F t x ∂box R
def spectrum (R : ℝ) (F : FieldTest) : Test :=
  fun k d t => ⟪polarization R k d.2,transform R F k d.1 t⟫
def transverse (R : ℝ) (F : FieldTest) :=
  ∀ k r t,⟪p R k,transform R F k r t⟫=0

variable {R : ℝ} {F : FieldTest} (hc : ∀ t,Continuous (F t))

theorem transverse_component (h : transverse R F) (k : Mode) (d : Ray) (t : ℝ) :
    spectrum R F k d t=transform R F k d.1 t d.2 := by
  let S := (ℝ ∙ p R k)ᗮ
  have hm : transform R F k d.1 t ∈ S :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h ..)
  have he := S.starProjection_inner_eq_zero (axis d.2).val _ hm
  rw [inner_sub_left,sub_eq_zero] at he
  change ⟪S.starProjection (axis d.2).val,transform R F k d.1 t⟫=_
  rw [←he]
  simp [axis,EuclideanSpace.inner_single_left]

theorem raw_beam (R : ℝ) (k : Mode) (l : Fin 3) (x : Spatial) :
    beam R 0 k l x=⟪polarization R k l,x⟫ := by
  simp [beam,gain]

include hc
theorem spatial_integral (R : ℝ) (k : Mode) (d : Ray) (t : ℝ) :
    spectrum R F k d t =
      unitMass R * ∫ x,part d.1 (harmonic R k x) * beam R 0 k d.2 (F t x) ∂box R := by
  have hi := box_int R (((part d.1).continuous.comp (harmonic_cont R k)).smul (hc t))
  have h := (innerSL ℝ (polarization R k d.2)).integral_comp_comm hi
  simp only [innerSL_apply,real_inner_smul_right] at h
  simp only [spectrum,transform,raw_beam,real_inner_smul_right]
  exact congrArg (unitMass R * ·) h.symm

variable {s : Finset Mode} {n : Finset Tone} (hr : 0<R) (Y : Coords s n)

theorem channel_integral (d : Ray) (t : ℝ) :
    (∫ x,vectorLine hr 0 Y d (t,x) (F t x) ∂box R)=
      ∑ i : s, spectrum R F i d t * response (freq_pos hr i) (signal Y i (ray d)) t := by
  simp only [vectorLine,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul,integral_const_mul]
  rw [integral_finset_sum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [spatial_integral hc]
    simp_rw [mul_assoc]
    rw [integral_const_mul];ring
  intro i _
  exact box_int R ((continuous_const.mul
    ((part _).continuous.comp (harmonic_cont ..))).mul ((beam ..).continuous.comp (hc t)))

theorem spatial_read (t : ℝ) :
    (∫ x,A hr 0 Y (t,x) (F t x) ∂box R)=
      ∑ i : s, ∑ d,spectrum R F i d t * response (freq_pos hr i) (signal Y i (ray d)) t := by
  simp only [A,ContinuousLinearMap.sum_apply]
  rw [integral_finset_sum]
  · simp_rw [channel_integral hc]
    exact Finset.sum_comm
  intro d _
  exact box_int R (((vector_cont hr 0 Y d).comp
    (continuous_const.prodMk continuous_id)).clm_apply (hc t))

end UV.SlabPhoton.Vacuum

end

/-! Identify the actual tested potential. Integrate the unsampled projected field in the physical cell and along the full carrier line, then pass to the Gaussian Hilbert-space limit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {s : Finset Mode} {n : Finset Tone} {R : ℝ} (hr : 0<R)
    (Y : Coords s n) {F : FieldTest} (hc : ∀ t,Continuous (F t))
    (hf : Admissible R (spectrum R F))

def pairingField (hr : 0<R) (Y : Coords s n) (F : FieldTest) :=
  ∫ t, ∫ x,A hr 0 Y (t,x) (F t x) ∂box R

theorem test_coordinate (f : Test) (i : s) :
    (∑ j : Port,∑ l : n,Y (i,j,l)*coefficients hr f (i.val,j,l.val)) =
      ∑ d,⟪signal Y i (ray d),smearing (freq_pos hr i) (f i d)⟫ := by
  rw [port_sum]
  simp only [no_scalar_test,mul_zero,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro d _
  rw [signal,sum_inner]
  simp only [real_inner_smul_left]
  rfl

theorem test_board (f : Test) :
    (∑ i : Board s n,Y i * coefficients hr f (embed s n i)) =
      ∑ i : s, ∑ d,⟪signal Y i (ray d),smearing (freq_pos hr i) (f i d)⟫ := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [Fintype.sum_prod_type]
  exact test_coordinate hr Y f i

include hc hf in
theorem tested_field :
    pairingField hr Y F=∑ i : Board s n,Y i * coefficients hr (spectrum R F) (embed s n i) := by
  have hi (i : s) (d : Ray) := component_int (freq_pos hr i)
    (hf.integrable i d) (signal Y i (ray d))
  unfold pairingField
  simp_rw [spatial_read hc,response]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun d _ => hi i d),test_board]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun d _ => hi i d)]
  exact Finset.sum_congr rfl fun d _ =>
    (smearing_inner (freq_pos hr i) (hf.integrable i d) (signal Y i (ray d))).symm

def panelField (hr : 0<R) (F : FieldTest) (j : ℕ) :=
  ∑ i∈trunc j,summand canonical (coefficients hr (spectrum R F)) i
def tested (hr : 0<R) (F : FieldTest) :=
  isonormal canonical (coefficients hr (spectrum R F))

include hc hf in
theorem panel_identification (j : ℕ) :
    (panelField hr F j : Sample → ℝ) =ᵐ[white Key]
      fun x => pairingField hr (cut (panels j) x) F := by
  apply (partial_ae canonical _ (trunc j)).trans
  apply ae_of_all
  intro x
  dsimp only
  rw [tested_field hr _ hc hf,cylinder,trunc,window,Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

include hf in
theorem tested_limit : Tendsto (panelField hr F) atTop (𝓝 (tested hr F)) :=
  (summand_summable canonical _ (maxwell_sum hr hf).summable).hasSum.comp trunc_limit

end UV.SlabPhoton.Vacuum

end

/-! The two-sided susceptibility in the neutral two-band preparation, including limits of smeared forms. Only passage to a limiting covariance assumes its convergence. A construction of a stationary infinite-volume state is a distinct assertion. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R a m σ g : ℝ}

def connected (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (F : FieldTest) :=
  variance (white Key) (matter hr ha m σ g L q) (tested hr F)

def slabForm (ha : 0<a) (m σ g q δ : ℝ) :=
  ∀ (R : ℝ) (hR : 1≤R) (L : ℝ) (f : Test),Admissible R f →
    Between δ (maxwell R f)
      (measured (zero_lt_one.trans_le hR) ha m σ g L q (coefficients (zero_lt_one.trans_le hR) f))

theorem physical_form (ha : 0<a) (q δ : ℝ) (h : slabForm ha m σ g q δ)
    (hR : 1≤R) (L : ℝ) (F : FieldTest) (hf : Admissible R (spectrum R F)) :
    Between δ (maxwell R (spectrum R F))
      (connected (zero_lt_one.trans_le hR) ha m σ g L q F) :=
  h R hR L _ hf

theorem limiting_form (ha : 0<a) (q δ : ℝ) (h : slabForm ha m σ g q δ)
    {I : Type*} {l : Filter I} [l.NeBot]
    (r L : I → ℝ) (hR : ∀ i,1≤r i) (f : I → Test)
    (hf : ∀ i,Admissible (r i) (f i)) {M V : ℝ}
    (hM : Tendsto (fun i => maxwell (r i) (f i)) l (𝓝 M))
    (hV : Tendsto (fun i => measured (zero_lt_one.trans_le (hR i)) ha m σ g (L i) q
      (coefficients (zero_lt_one.trans_le (hR i)) (f i))) l (𝓝 V)) :
    Between δ M V :=
  between_limit hM hV (Eventually.of_forall fun i => h (r i) (hR i) (L i) _ (hf i))

theorem neutral_susceptibility (hs : 0<σ) (hg : 2*|g|<m) :
    ∃ c : ℝ,0<c ∧ ∀ (a : ℝ) (ha : 0<a) (q : ℝ),slabForm ha m σ g q (c*q^2) := by
  obtain ⟨C,hC,h⟩ := uniform_budget hs hg
  have hp : 0<C+1 := by linarith
  refine ⟨52192*(C+1),by positivity,fun a ha q R hR L f hf => ?_⟩
  have hr := zero_lt_one.trans_le hR
  have hm := maxwell_sum hr hf
  rw [←hm.tsum_eq]
  exact exact_between hr ha hs hg hR hp.le ((h R hR).2.trans (by linarith))
    L q _ hm.summable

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
  rw [wave,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero,realPart,read]

def liftIndex (n : ℕ) := Equiv.arrowCongr (Equiv.refl (Fin n)) winding

theorem wave_identity (m σ g : ℝ) (w : Fin (2*k+2) → Wind) (v : Walk (2*k+2)) :
    wave m σ g R q B (w,v) = twoBandPhysicalPolygon k B.field B.scalarPart
      m q g σ (side R) (side R) (side R) (liftIndex _ w) v := by
  rw [twoBandPhysicalPolygon,Finset.prod_mul_distrib,←Complex.exp_sum]
  simp only [wave,
    signed,sign,stepsOf,cycle_step,Complex.ofReal_prod,charge,line,link,
    Complex.ofReal_mul,Complex.ofReal_sum,←Finset.mul_sum]
  congr 2
  have hi (i : Fin (2*k+2)) : liftIndex _ w i = winding (w i) := rfl
  simp only [hi]
  ring

include hs hg hR
theorem wave_int (k : ℕ) :
    Integrable (wave (k:=k) m σ g R q B) (words L R k) :=
  (absolute hs hg hR L (2*k+1)).1.mono' (wave_meas q B m σ g).aestronglyMeasurable
    (ae_of_all _ fun P => (wave_norm q B m σ g P).le)

theorem wave_cycle (k : ℕ) :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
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
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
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
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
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

/-! Finite collections of arbitrarily long polygons and their signed linear combinations. Group the time-oriented scalar charges before squaring, so that the Coulomb factor includes interactions between different legs and different words. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Packet := Σ k : ℕ,Path k

variable {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    {R a : ℝ} (hr : 0<R) (ha : 0<a)

def collective (hr : 0<R) (a : ℝ) (b : I → ℝ) (P : I → Packet) (i : Key) :=
  ∑ l,b l * feature hr a (P l).2 i
def temporal (u : Sample) (i : Key) := if i.2.1.2=none then u i else 0
def spatial (u : Sample) (i : Key) := if i.2.1.2=none then 0 else u i

theorem split_probe (u : Sample) : spatial u + temporal u=u := by
  funext i; simp only [Pi.add_apply,spatial,temporal];split <;> simp

theorem split_square (u : Sample) (i : Key) :
    spatial u i^2+temporal u i^2=u i^2 := by
  unfold spatial temporal;split <;> simp

theorem split_sum {u : Sample} (h : Summable fun i => u i ^ 2) :
    Summable (fun i => spatial u i ^2) ∧ Summable (fun i => temporal u i^2) := by
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
      (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (split_square u i)) h
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (split_square u i)) h

include ha in
theorem collective_sum : Summable (fun i => collective hr a b P i ^ 2) := by
  have hs (l) : Summable (fun i => (b l * feature hr a (P l).2 i)^2) := by
    simp_rw [mul_pow]
    exact (feature_sum hr ha _).mul_left _
  have hh : Summable (fun i => ∑ l,(b l * feature hr a (P l).2 i)^2) :=
    summable_sum fun l _ => hs l
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun i => sum_square (fun l => b l * feature hr a (P l).2 i)) (hh.mul_left _)

def instant (R a : ℝ) (p : Packet) (k : Mode) (r : Bool) :=
  ∑ j, (unitMass R * gain R a k * part r (harmonic R k (p.2.2 j).2)) •
    gate (p.2.2 j).1 (p.2.2 (finRotate _ j)).1
def chargeDensity (R a : ℝ) (b : I → ℝ) (P : I → Packet) (k : Mode) (r : Bool) :=
  ∑ l, b l • instant R a (P l) k r

theorem vertical_factor (R a : ℝ) (x y : Step) (k : Mode) (r : Bool) :
    verticalSource R a x y k r =
      (freq R k)⁻¹ • ((unitMass R * gain R a k * part r (harmonic R k x.2)) • gate x.1 y.1) := by
  rw [verticalSource,mul_comm (harmonic ..),←Complex.real_smul,map_smul,smul_eq_mul,smul_smul]
  rw [div_eq_mul_inv]
  congr 1
  ring

theorem instant_row (a : ℝ) (p : Packet) (k : Mode) (r : Bool) (j : Tone) :
    feature hr a p.2 (k,scalar r,j) = (freq R k)⁻¹ * ⟪clockBasis j,instant R a p k r⟫ := by
  simp only [feature,row,linkSource,scalar,vertical_factor,real_inner_smul_right,instant,inner_sum,
    Finset.mul_sum]

theorem density_row (a : ℝ) (k : Mode) (r : Bool) (j : Tone) :
    temporal (collective hr a b P) (k,scalar r,j) =
      (freq R k)⁻¹ * ⟪clockBasis j,chargeDensity R a b P k r⟫ := by
  change (∑ l, b l * feature hr a (P l).2 (k,scalar r,j)) = _
  simp only [instant_row,chargeDensity,inner_sum,real_inner_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end UV.SlabPhoton.Vacuum

end

/-! Characteristic function of a real white-noise probe. The scalar Gaussian contributes its full quadratic form even for signed sums of inserts on overlapping time intervals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


open ProbabilityTheory
variable {I : Type}
def character (u : ℝ) := Complex.exp ((u:ℂ)*Complex.I)
theorem character_cont : Continuous character := by unfold character;fun_prop

theorem white_slot (t : ℝ) : (∫ x,character (t*x) ∂gaussianReal 0 1) =
    Complex.exp (-((t:ℂ)^2)/2) := by
  simp only [character,Complex.ofReal_mul,←charFun_apply_real]
  rw [charFun_gaussianReal]
  congr 1
  simp [neg_div]

theorem white_vector [Fintype I] (u : I → ℝ) (q : ℝ) :
    (∫ x,character (q*pairing u x) ∂iid I) =
      Complex.exp ((-(q^2*power u)/2:ℝ):ℂ) := by
  have he (x : I → ℝ) : character (q*pairing u x)=∏ i, character (q*u i*x i) := by
    unfold character pairing
    rw [←Complex.exp_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
    exact congrArg Complex.exp (Finset.sum_congr rfl fun _ _ => by rw [mul_assoc])
  simp_rw [he]
  rw [iid,integral_fintype_prod_eq_prod (fun i y => character (q*u i*y))]
  simp_rw [white_slot]
  rw [←Complex.exp_sum]
  congr 1
  simp only [power,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,
    Complex.ofReal_sum,Complex.ofReal_pow,mul_pow]
  rw [←Finset.sum_div,Finset.sum_neg_distrib,←Finset.mul_sum]

theorem white_cylinder (s : Finset I) (u : I → ℝ) (q : ℝ) :
    (∫ x,character (q*cylinder s u x) ∂white I) =
      Complex.exp ((-(q^2*SlabPhoton.cost s u)/2:ℝ):ℂ) := by
  have hm : Measurable (fun x => character (q*pairing (s.restrict u) x)) := by
    apply character_cont.measurable.comp
    unfold pairing
    fun_prop
  have h := white_vector (s.restrict u) q
  rw [power_restrict,←(restriction s).map_eq,integral_map (restriction s).measurable.aemeasurable
    hm.aestronglyMeasurable] at h
  simpa only [cylinder_restrict] using h

theorem white_character [Countable I] (u : I → ℝ) (hu : Summable fun i => u i ^2) (q : ℝ) :
    (∫ x,character (q*isonormal (MeasurePreserving.id (white I)) u x) ∂white I) =
      Complex.exp ((-(q^2*(∑' i,u i^2))/2:ℝ):ℂ) := by
  let hx := MeasurePreserving.id (white I)
  let G := fun s : Finset I => ∑ i∈s,summand hx u i
  have ht : Tendsto G atTop (𝓝 (isonormal hx u)) := (summand_summable hx u hu).hasSum
  obtain ⟨s,hs,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  have ha : Tendsto (fun n => ∫ x,character (q*G (s n) x) ∂white I)
      atTop (𝓝 (∫ x,character (q*isonormal hx u x) ∂white I)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (character_cont.measurable.comp (measurable_const.mul
        (Lp.stronglyMeasurable (G (s n))).measurable)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
    exact h.mono fun _ hx' => (character_cont.tendsto _).comp (hx'.const_mul q)
  have he (n) : (∫ x,character (q*G (s n) x) ∂white I)=
      Complex.exp ((-(q^2*SlabPhoton.cost (s n) u)/2:ℝ):ℂ) := by
    rw [←white_cylinder]
    exact integral_congr_ae ((partial_ae hx u (s n)).mono fun _ hu' =>
      congrArg (fun z => character (q*z)) hu')
  simp_rw [he] at ha
  have hc : Continuous (fun t : ℝ => Complex.exp ((-(q^2*t)/2:ℝ):ℂ)) := by fun_prop
  exact tendsto_nhds_unique ha ((hc.tendsto _).comp (hu.hasSum.comp hs))

end UV.SlabPhoton.Vacuum

end

/-! The instantaneous Coulomb action. Its time integral is the squared L² norm of the combined signed density. The zero-mean Gauss inverse acts only on nonzero spatial modes. Splitting into scalar and transverse coordinates gives the exact Gaussian factorization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    {R a : ℝ} (hr : 0<R) (ha : 0<a)

def gaussForm (R a : ℝ) (b : I → ℝ) (P : I → Packet) (k : Mode) :=
  (∑ r, ‖chargeDensity R a b P k r‖^2) / freq R k ^2
def gaussAction (R a : ℝ) (b : I → ℝ) (P : I → Packet) := ∑' k,gaussForm R a b P k

theorem gauss_mode (a : ℝ) (k : Mode) (r : Bool) :
    (∑' j : Tone,temporal (collective hr a b P) (k,scalar r,j)^2) =
      ‖chargeDensity R a b P k r‖^2 / freq R k ^2 := by
  simp only [density_row,mul_pow,tsum_mul_left,(clock_sum (chargeDensity R a b P k r)).tsum_eq,
    inv_pow,div_eq_mul_inv]
  exact mul_comm ..

include ha
theorem gauss_value : HasSum (gaussForm R a b P)
    (∑' i,temporal (collective hr a b P) i ^2) := by
  let u := temporal (collective hr a b P)
  have hu : Summable (fun i => u i ^2) := (split_sum (collective_sum b P hr ha)).2
  have he (k : Mode) : (∑' i : Port × Tone,u (k,i)^2)=gaussForm R a b P k := by
    rw [(hu.prod_factor k).tsum_prod,tsum_fintype,port_sum,gaussForm,Finset.sum_div]
    have hv (d : Ray) (j : Tone) : u (k,ray d,j)=0 := by simp [u,temporal,ray]
    simp only [hv,zero_pow (by decide : 2≠0),tsum_zero,Finset.sum_const_zero,add_zero]
    exact Finset.sum_congr rfl fun r _ => gauss_mode b P hr a k r
  rw [hu.tsum_prod]
  exact hu.prod.hasSum.congr_fun fun k => (he k).symm

theorem scalar_gaussian (q : ℝ) :
    (∫ x,character (q*isonormal canonical (temporal (collective hr a b P)) x) ∂white Key) =
      (exp (-(q^2*gaussAction R a b P)/2):ℂ) := by
  have hu := (split_sum (collective_sum b P hr ha)).2
  rw [Complex.ofReal_exp,gaussAction,(gauss_value b P hr ha).tsum_eq]
  exact white_character _ hu q

theorem factor (q : ℝ) :
    let u := collective hr a b P
    (∫ x,character (q*isonormal canonical u x) ∂white Key) =
      (exp (-(q^2*gaussAction R a b P)/2):ℂ) *
        (∫ x,character (q*isonormal canonical (spatial u) x) ∂white Key) := by
  intro u
  have hu : Summable (fun i => u i ^2) := collective_sum b P hr ha
  have h := split_sum hu
  have he : (∑' i,u i ^2)=(∑' i,spatial u i ^2)+gaussAction R a b P := by
    rw [gaussAction,(gauss_value b P hr ha).tsum_eq,←h.1.tsum_add h.2]
    exact tsum_congr fun i => (split_square u i).symm
  exact (white_character u hu q).trans (by
    rw [show (∫ x,character (q*isonormal canonical (spatial u) x) ∂white Key) = _
      from white_character _ h.1 q,Complex.ofReal_exp,←Complex.exp_add,he]
    congr 1
    push_cast
    ring)

end UV.SlabPhoton.Vacuum

end

/-! The characteristic functional is taken on the very same jointly measurable line values used in the full logarithm. A finite product of phases admits one scalar factor with all diagonal and off-diagonal contributions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    {R a : ℝ} (hr : 0<R) (ha : 0<a)

omit [Fintype I] in
theorem weighted_ae (B : I → Lp ℝ 2 (white Key)) (f : I → Sample → ℝ)
    (h : ∀ i,(B i : Sample → ℝ) =ᵐ[white Key] f i) (s : Finset I) :
    (⇑(∑ l∈s,b l • B l)) =ᵐ[white Key] fun x => ∑ l∈s,b l * f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 (white Key))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (b i • B i) (∑ l∈s,b l • B l),Lp.coeFn_smul (b i) (B i),
      h i,ih] with x h₁ h₂ h₃ h₄
    rw [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄,Finset.sum_insert hi]

theorem finite_sum_current (a : ℝ) (n : ℕ) :
    (∑ i∈trunc n,summand canonical (collective hr a b P) i) =
      ∑ l,b l • finiteCurrent hr a n (P l).2 := by
  apply Lp.ext
  apply (partial_ae canonical _ _).trans
  refine EventuallyEq.trans ?_ (weighted_ae b _ (fun l x => truncated hr a n ((P l).2,x))
    (fun l => finite_ae hr a n (P l).2) Finset.univ).symm
  apply ae_of_all
  intro x
  simp only [cylinder,truncated,collective,id_eq,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

include ha
theorem assemble_current :
    isonormal canonical (collective hr a b P) = ∑ l,b l • fullCurrent hr a (P l).2 := by
  have h := (summand_summable canonical _ (collective_sum b P hr ha)).hasSum.comp trunc_limit
  have hu : Tendsto (fun n => ∑ l,b l • finiteCurrent hr a n (P l).2) atTop
      (𝓝 (∑ l,b l • fullCurrent hr a (P l).2)) :=
    tendsto_finset_sum _ fun l _ => (current_limit hr ha (P l).2).const_smul (b l)
  exact tendsto_nhds_unique h (hu.congr (fun n => (finite_sum_current b P hr a n).symm))

theorem integrated_phases (q : ℝ) :
    (∫ x,∏ l,character (q*b l*actual hr ha (P l).1 ((P l).2,x)) ∂white Key) =
      (exp (-(q^2*gaussAction R a b P)/2):ℂ) *
        (∫ x,character (q*isonormal canonical (spatial (collective hr a b P)) x) ∂white Key) := by
  apply Eq.trans _ (factor b P hr ha q)
  rw [assemble_current b P hr ha]
  apply integral_congr_ae
  filter_upwards [weighted_ae b _ (fun l x => actual hr ha (P l).1 ((P l).2,x))
    (fun l => exact_ae hr ha (P l).2) Finset.univ] with x hx
  rw [hx]
  unfold character
  rw [←Complex.exp_sum,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]
  exact congrArg Complex.exp (Finset.sum_congr rfl fun _ _ => by rw [mul_assoc])

end UV.SlabPhoton.Vacuum

end

/-! Common-sample identification with the actual finite-slab vacuum. For each coupling the same sequence realizes the unexpanded matter weight almost surely for every choice of slot basis. The probes themselves have no harmonic attenuation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)

def vacuumDet {J : Type*} [DecidableEq J] (R L : ℝ) (b : HilbertBasis J ℂ (Lp ℂ 2 (slab L R)))
    (B : Background R) (hm : 0≤m) (q g : ℝ) (hs : 0<σ) (hp : 0<side R) :=
  let U := twoBandSlabOperator true L B.cf B.cs hm q g hs hp hp hp
  let V := twoBandSlabOperator false L B.cf B.cs hm q g hs hp hp hp
  schurNuclearDet (fun i => V.adjoint (b i)) (fun i => U (b i))

include hs hg hR
theorem determinant_limit :
    let hm : 0 ≤ m := (abs_nonneg g).trans (by linarith [abs_nonneg g])
    ∃ u : ℕ → ℕ,Tendsto u atTop atTop ∧
      ∀ᵐ x ∂white Key, ∀ {J : Type} [DecidableEq J] (b : HilbertBasis J ℂ (Lp ℂ 2 (slab L R))),
      Tendsto (fun i => vacuumDet R L b (fields hr a (cut (panels (u i)) x)) hm q g hs
        (side_pos hr)) atTop (𝓝 (matter hr ha m σ g L q x:ℂ)) := by
  intro hm
  obtain ⟨u,hu,he⟩ := weight_limit_ae hr ha hs hg hR L q
  refine ⟨u,hu,he.mono fun x hx => ?_⟩
  intro J _ b
  have hv (i) : vacuumDet R L b (fields hr a (cut (panels (u i)) x)) hm q g hs (side_pos hr) =
      (weightProj hr m σ g a L q (u i) x:ℂ) := determinant hs hg hR L q _ b
  simp_rw [hv]
  exact (Complex.continuous_ofReal.tendsto _).comp hx

theorem panel_covariance {F : FieldTest} (hc : ∀ t,Continuous (F t))
    (hf : Admissible R (spectrum R F)) :
    Tendsto (fun j => variance (white Key) (matter hr ha m σ g L q)
      (fun x => pairingField hr (cut (panels j) x) F)) atTop
        (𝓝 (connected hr ha m σ g L q F)) := by
  have h := variance_cont (μ := white Key) (matter_meas hr ha hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ (dominated hr ha hs hg hR L q))
  exact ((h.tendsto _).comp (tested_limit hr hf)).congr
    (fun j => variance_ae _ (panel_identification hr hc hf j))

end UV.SlabPhoton.Vacuum

end

/-! The empty harmonic mode carries no total scalar charge on any carrier slice. The signed interval sum vanishes in L² without balancing distinct spatial profiles. The nonzero modes retain every self and cross term. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


theorem neutral_packet (p : Packet) :
    (∑ j,gate (p.2.2 j).1 (p.2.2 (finRotate _ j)).1)=0 := by
  let x := fun j => (p.2.2 j).1
  let G := ∑ j,gate (x j) (x (finRotate _ j))
  have h (i : Tone) : ⟪clockBasis i,G⟫=0 := by
    let f := fun j => ∫ t in (0:ℝ)..x j,sound i t
    have he (j) : ⟪clockBasis i,gate (x j) (x (finRotate _ j))⟫ = f (finRotate _ j)-f j :=
      (gate_sound _ _ _).trans (primitive_move _ _ (sound_cont i))
    simp only [G,inner_sum,he,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate _) f,sub_self]
  have hg := (clock_sum G).tsum_eq
  simp only [h,zero_pow (by decide : 2≠0),tsum_zero] at hg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hg.symm)

theorem self_cross {I : Type} [Fintype I] (b : I → ℝ) (P : I → Packet)
    (R a : ℝ) (k : Mode) (r : Bool) :
    ‖chargeDensity R a b P k r‖^2=
      ∑ i,∑ j,b i*b j*⟪instant R a (P i) k r,instant R a (P j) k r⟫ := by
  rw [←real_inner_self_eq_norm_sq,chargeDensity,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]

theorem overlap (t u v w : ℝ) (h₁ : t≤u) (h₂ : v≤w) :
    ⟪gate t u,gate v w⟫=volume.real (Ioc t u ∩ Ioc v w) := by
  rw [gate,gate,if_pos h₁,if_pos h₂,strip,strip,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Ioc measurableSet_Ioc measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne]

end UV.SlabPhoton.Vacuum

end

