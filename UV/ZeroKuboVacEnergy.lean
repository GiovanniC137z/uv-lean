import UV.ZeroKuboVacLag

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
