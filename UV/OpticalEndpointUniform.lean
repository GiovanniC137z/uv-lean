import UV.OpticalEndpointOrders

/-! Factorial control on every bounded time interval, also for the reversed and complex-phase hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m C R t : ℝ} {V : ℝ→ℂ}

theorem majorant_step {F : ℝ→Pair} {n : ℕ} (hc : 0≤C)
    (bound : ∀ s, |s|≤R → ‖F s‖≤C*lump C n |s|) (ht : |t|≤R) :
    ‖∫ s in (0:ℝ)..t,F s‖ ≤ lump C (n+1) |t| := by
  rw [←next_lump]
  have i : IntervalIntegrable (fun s=>C*lump C n s) volume 0 |t| :=
    (show Continuous (fun s=>C*lump C n s) from by unfold lump; fun_prop).intervalIntegrable _ _
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at i ht ⊢
    refine intervalIntegral.norm_integral_le_of_norm_le p ?_ i
    exact ae_of_all _ fun s hs=>by
      have h := abs_of_pos hs.1
      simpa only [h] using bound s (h.trans_le (hs.2.trans ht))
  · have e : (∫ s in (0:ℝ)..t,F s) = -(∫ s in (0:ℝ)..|t|,F (-s)) := by
      rw [intervalIntegral.integral_comp_neg,abs_of_nonpos p,neg_neg,neg_zero,
        intervalIntegral.integral_symm,neg_neg]
    rw [e,norm_neg]
    refine intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg _) ?_ i
    exact ae_of_all _ fun s hs=>by
      have h : |-s|=s := (abs_neg _).trans (abs_of_pos hs.1)
      simpa only [h] using bound (-s) (h.trans_le (hs.2.trans ht))

theorem iter_bound (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ) :
    ∀ t,|t|≤R → ‖iter m V n t‖ ≤ lump C n |t| := by
  induction n with
  | zero =>
    intro t _
    simp [iter,lump,Prod.norm_def]
  | succ n ih =>
    intro t ht
    rw [iter]
    refine majorant_step hc (fun s hs=>?_) ht
    exact (velocity ..).trans (mul_le_mul (b s hs) (ih s hs) (norm_nonneg _) hc)

theorem iter_disk (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ)
    (ht : |t|≤R) : ‖iter m V n t‖ ≤ lump C n R := by
  apply (iter_bound hc b n t ht).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ht hc) _) (by positivity)

theorem disk_bound (m : ℝ) (v : Continuous V) (R : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ s,|s|≤R → |m|+‖V s‖≤C := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn v.continuousOn
  exact ⟨|m|+|B|,by positivity,fun s hs =>
    add_le_add le_rfl ((h s (abs_le.mp hs)).trans (le_abs_self _))⟩

def series (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ∑' n,iter m V n t

theorem series_sum (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasSum (fun n=>iter m V n t) (series m V t) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  exact ((Real.summable_pow_div_factorial (C*|t|)).of_norm_bounded
    (fun n=>iter_disk h b n le_rfl)).hasSum

theorem series_ct (m : ℝ) (v : Continuous V) : Continuous (series m V) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,h,b⟩ := disk_bound m v (|t|+1)
  have a : ContinuousOn (series m V) (Icc (-(|t|+1)) (|t|+1)) :=
    continuousOn_tsum (fun n=>(iter_ct m V v n).continuousOn)
      (Real.summable_pow_div_factorial (C*(|t|+1)))
      (fun n _ hs=>iter_disk h b n (abs_le.mpr hs))
  exact a.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

end Flow

end UV.OpticalMoment
