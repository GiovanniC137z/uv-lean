import UV.PairPlaneArgument
import UV.ContinuationPoleBoundary
import UV.QEDReferenceBoundary

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open SectorPlane

theorem poisson_at_zero {f : ℝ → ℝ} (hm : Measurable f) (hf : ContinuousAt f 0)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun ε => ∫ v : ℝ, polePoisson ε v * f v) (𝓝[>] 0) (𝓝 (π*f 0)) := by
  have h : Tendsto (fun ε => ∫ t : ℝ, (1+t^2)⁻¹ * f (ε*t)) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, (1+t^2)⁻¹*f 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => (1+t^2)⁻¹)
      (.of_forall fun ε => by apply Measurable.aestronglyMeasurable; fun_prop)
      (.of_forall fun ε => ae_of_all _ fun t => ?_) integrable_inv_one_add_sq ?_
    · rw [norm_mul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hb _)
    filter_upwards with t
    have ht : Tendsto (fun ε : ℝ => ε*t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun ε : ℝ => ε*t) by fun_prop).continuousAt
        |>.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
    exact tendsto_const_nhds.mul (hf.tendsto.comp ht)
  rw [integral_mul_const,integral_univ_inv_one_add_sq] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (pole_poisson_scaling f hε).symm

def rim (d : ℕ) (L a ε : ℝ) := -(PhiC d L ⟨a,ε⟩).im

theorem rim_limit (d : ℕ) (hL : 0 < L) {a : ℝ} (ha : a ≠ 0) :
    Tendsto (rim d L a) (𝓝[>] 0) (𝓝 (if a < 0 then π/2*b d L (-a) else 0)) := by
  let f := (Ioi (0:ℝ)).indicator (b d L)
  have hm : Measurable f := (b_cont d L).measurable.indicator measurableSet_Ioi
  have hc : ContinuousAt f (-a) := by
    rcases lt_or_gt_of_ne ha with h|h
    · exact (b_cont d L).continuousAt.congr (by
        filter_upwards [Ioi_mem_nhds (neg_pos.mpr h)] with v hv
        exact (indicator_of_mem hv _).symm)
    exact (continuousAt_const (y:=(0:ℝ))).congr (by
      filter_upwards [Iio_mem_nhds (neg_neg_of_pos h)] with v hv
      exact (indicator_of_notMem (not_lt.mpr (mem_Iio.mp hv).le : v ∉ Ioi (0:ℝ)) _).symm)
  have hb (v) : ‖f v‖ ≤ 1 := by
    by_cases hv : v ∈ Ioi (0:ℝ)
    · rw [show f v = b d L v from indicator_of_mem hv _,Real.norm_of_nonneg (b_range d L v).1]
      exact (b_range d L v).2
    simp [f,hv]
  have h := (poisson_at_zero (f:=fun v => f (v-a)) (by fun_prop)
    ((show ContinuousAt f (0-a) by simpa using hc).comp (f:=fun v => v-a) (x:=0) (by fun_prop)) (fun _ => hb _)).const_mul (1/2:ℝ)
  have h0 : (1/2:ℝ)*(π*f (0-a)) = (if a < 0 then π/2*b d L (-a) else 0) := by
    by_cases he : a < 0 <;> simp [f,he]
    ring
  rw [h0] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rim,PhiC_im d hL (show 0 < (⟨a,ε⟩:ℂ).im from hε)]
  congr 1
  rw [← integral_add_left_eq_self (fun v => polePoisson ε v * f (v-a)) a,dt,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with v
  rw [add_sub_cancel_left]
  by_cases hv : v ∈ Ioi (0:ℝ)
  · simp only [f,indicator_of_mem hv,Pkernel,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,polePoisson]
    ring
  simp [f,hv]

end UV.PairPlane
