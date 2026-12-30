import UV.NeighborMajorant
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Away from neighboring poles the rational summands have a single summable majorant on each bounded frequency set. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.Neighbor
variable {μ b : ℝ}


def piece (μ b : ℝ) (n : ℕ) (z : ℂ) :=
  (P μ b n:ℂ)/(z+S μ b n)+(Q μ b n:ℂ)/(z+S μ b n)^2

def scale (R d : ℝ) := 1+(1+R)/d

theorem bound (hm : 0<μ) (hb : 0<b) {d R : ℝ} (hd : 0<d)
    (n : ℕ) (z : ℂ) (hr : ‖z‖ ≤ R) (hz : d≤‖z+S μ b n‖) :
    ‖piece μ b n z‖ ≤ scale R d^2 * cost μ b n := by
  obtain ⟨hs,hp,hq⟩ := pos_all hm hb n
  have hR := (norm_nonneg _).trans hr
  have h1 : 1≤scale R d := by unfold scale; exact le_add_of_nonneg_right (by positivity)
  have hk : 0<scale R d := zero_lt_one.trans_le h1
  have hS : S μ b n ≤ ‖z+S μ b n‖+R := by
    have h := norm_sub_le (z+(S μ b n:ℂ)) z
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hs.le] at h
    exact h.trans (add_le_add_left hr _)
  have hv := hd.trans_le hz
  have he : (1:ℝ)+S μ b n ≤ scale R d * ‖z+S μ b n‖ := by
    unfold scale
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    have h : 1+R≤(1+R)*‖z+S μ b n‖/d :=
      (le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hz (by positivity))
    linarith
  have hl : (1:ℝ)+S μ b n ≤ scale R d^2*‖z+S μ b n‖ :=
    he.trans (mul_le_mul_of_nonneg_right (by nlinarith) hv.le)
  have hl' : (1+S μ b n)^2 ≤ scale R d^2*‖z+S μ b n‖^2 := by
    rw [←mul_pow]
    gcongr
  unfold piece
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp.le,Real.norm_of_nonneg hq.le,cost,mul_add,←mul_div_assoc,←mul_div_assoc]
  apply add_le_add
  · rw [div_le_div_iff₀ hv (by positivity),mul_comm (scale R d^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hp.le
  · rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm (scale R d^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left hl' hq.le

end UV.LateFinish.Neighbor
