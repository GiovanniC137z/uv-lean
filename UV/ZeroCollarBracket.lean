import UV.ZeroCollarRiemann
import UV.ZeroCollarFloor

/-! Two-sided comparison with the radial integral, uniform over all nonnegative squared angular shifts. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {t x : ℝ} {n : ℕ}

theorem bracket (B : Tower x) (hx : 0≤x) (ht : 0<t) (hn : 0<n) :
    |B.trace t-simpleTrace x t| ≤ 2*n+free t/n := by
  have h₁ := (trace_upper B hx ht hn).2
  have h₂ := trace_lower B hx ht hn
  obtain ⟨hl,hu⟩ := simple_bounds hx ht hn
  have hg := roof_gap hx ht hn
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem edge_exp_le (hx : 0≤x) (ht : 0<t) (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) :
    density x t r ≤ exp (-t*x) := by
  rw [density,if_pos hr.1]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
  have hp := hr.1
  have he : x≤x/r^8 := (le_div_iff₀ (by positivity : 0<r^8)).mpr
    (mul_le_of_le_one_right hx (pow_le_one₀ hp.le hr.2.le))
  exact he.trans (le_add_of_nonneg_left (by positivity))

theorem simple_major (hx : 0≤x) (ht : 0<t) : simpleTrace x t ≤ free t * exp (-t*x) := by
  apply mul_le_mul_of_nonneg_left _ (free_pos ht).le
  apply (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((density_mono hx ht.le).intervalIntegrable 0 1) intervalIntegrable_const
    (edge_exp_le hx ht)).trans_eq
  simp

end UV.QuarticTrace