import UV.ZeroCollarFamily
import UV.ZeroCollarSimple
import UV.ZeroCollarVanishing
import UV.ZeroCollarShift

/-! Comparison of the full, bilateral relative normal heat traces. The tail is estimated in pairs only after proving absolute convergence at each positive time. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {s t : ℝ} (S : Family)

theorem heat_summable (ht : 0<t) (a : ℝ) : Summable (sample (heat S t) a) := by
  apply sample_summable (C:=heat S t 0) ht _ a
  intro x hx
  refine ⟨heat_nn S _ _,?_⟩
  simpa only [sub_zero,mul_comm] using heat_decay S ht le_rfl hx

theorem proxy_summable (ht : 0<t) (a : ℝ) :
    Summable (sample (fun x => proxy x t) a) :=
  sample_summable (C:=free t) ht (fun _ => proxy_bounds ht) a

theorem close (hs : 0<s) (hu : s≤1) (x : ℝ) (hx : 0≤x) :
    |scaled S s x-approx s x|≤9*s := by
  rw [scaled,approx,heat_eq S hx]
  exact scaled_error (S x hx) hx hs hu

theorem scaled_control (hs : 0<s) (hu : s≤1) : Control (scaled S s) := by
  refine ⟨fun _ _ h k => scaled_decreases S hs h k,scaled_bend S hs,?_⟩
  intro j hj
  have h₀ := abs_le.mp (close S hs hu 0 le_rfl)
  have h₁ := abs_le.mp (close S hs hu _ (sq_nonneg j))
  have hj' : 1≤√j := le_sqrt_of_sq_le (by simpa using hj)
  linarith only [h₀.2,h₁.1,hj',hu,approx_deficit hs hj]

theorem approx_control (hs : 0<s) : Control (approx s) := by
  refine ⟨fun _ _ h k => mul_le_mul_of_nonneg_left
    (proxy_decreases (by positivity : 0<s^8) h k) (pow_nonneg hs.le 3),approx_bend hs,?_⟩
  intro j hj
  exact (approx_deficit hs hj).trans (mul_le_mul_of_nonneg_right (by norm_num) (sqrt_nonneg _))

theorem relative_comparison (a : ℝ) :
    Tendsto (fun s => loss (scaled S s) a-loss (approx s) a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply loss_error_limit
  intro s hs hu
  exact ⟨scaled_control S hs hu,approx_control hs,
    fun b => (heat_summable S (by positivity : 0<s^8) b).mul_left (s^3),
    fun b => (proxy_summable (by positivity : 0<s^8) b).mul_left (s^3),close S hs hu⟩

end UV.QuarticTrace