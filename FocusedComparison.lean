import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
  zero_mem' := ⟨0,continuous_zero,Lp.coeFn_zero.symm⟩
  add_mem' := by
    rintro x y ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g,hf.add hg,?_⟩
    exact (ef.add eg).trans (Lp.coeFn_add x y).symm
  smul_mem' := by
    rintro c x ⟨f,hf,ef⟩
    refine ⟨c • f,continuous_const.smul hf,?_⟩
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

def seq (j : ℕ) : Signal := (denseSeq regular j).val
theorem seq_dense : DenseRange seq := by
  have h : DenseRange (fun x : regular => (x.val : Signal)) := by
    simpa only [DenseRange,Subtype.range_coe] using regular_dense
  exact h.comp (denseRange_denseSeq _) continuous_subtype_val

def steps := gramSchmidtNormed ℝ seq
abbrev Tone := {j : ℕ // steps j≠0}

theorem step_span : Submodule.span ℝ (range steps) = Submodule.span ℝ (range seq) :=
  (span_gramSchmidtNormed_range ℝ seq).trans (span_gramSchmidt ℝ seq)

theorem steps_regular (j : ℕ) : steps j ∈ regular := by
  have h : Submodule.span ℝ (range steps) ≤ regular := by
    rw [step_span]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (denseSeq regular i).property)
  exact h (Submodule.subset_span (mem_range_self j))

def tone (j : Tone) := steps j.val
theorem tone_orthogonal : Orthonormal ℝ tone :=
  gramSchmidtNormed_orthonormal' ℝ seq

theorem tone_complete :
    ⊤ ≤ (Submodule.span ℝ (range tone)).topologicalClosure := by
  have h : Submodule.span ℝ (range seq) ≤ Submodule.span ℝ (range tone) := by
    rw [← step_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    by_cases hj : steps j=0
    · exact hj ▸ (Submodule.zero_mem _)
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
  exact ((integrableOn_exp_mul_Iic hk t).const_mul _).integrable_indicator measurableSet_Iic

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
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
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
      rw [ht,hu,Real.inner_apply]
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
  convert hc.continuousAt (x:=x) using 2
  simp
  ring_nf
  simp

end UV.SlabPhoton.Vacuum

end

