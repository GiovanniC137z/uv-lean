import UV.ZeroKuboVacDense
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
