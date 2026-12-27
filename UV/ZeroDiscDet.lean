import UV.ChordCauchy
import Mathlib.Analysis.Complex.Schwarz

/-! A trace and Hilbert–Schmidt comparison for two real backgrounds.
A complex disc is taken only in the space of determinant arguments.
Its radius is reciprocal to the size of the perturbation. -/

noncomputable section
open Filter Metric Real Set
open scoped Topology
namespace UV.WilsonCharge

open private split_cut_bound from UV.ChordCauchy

variable {I : Type} [DecidableEq I] {u v : TraceKernel I} {R : ℝ}

def margin (x : TraceKernel I) := (‖x.1‖+1)+(‖x.2‖+1)^2/2

theorem margin_bound (s : Finset I) (hu : margin u ≤ R) (w : TraceKernel I) (hw : ‖w-u‖ ≤ 1) :
    ‖restoredCut s w‖ ≤ exp R := by
  have h₁ := (norm_fst_le (w-u)).trans hw
  have h₂ := (norm_snd_le (w-u)).trans hw
  have t : ‖w.1‖ ≤ ‖u.1‖+1 := by linarith [norm_le_norm_sub_add w.1 u.1,
    (show ‖w.1-u.1‖ ≤ 1 from h₁)]
  have h : ‖w.2‖ ≤ ‖u.2‖+1 := by linarith [norm_le_norm_sub_add w.2 u.2,
    (show ‖w.2-u.2‖ ≤ 1 from h₂)]
  exact (split_cut_bound s w).trans (exp_le_exp.mpr ((add_le_add t
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      zero_le_two)).trans hu))

theorem cut_lipschitz (s : Finset I) (hu : margin u ≤ R) (hv : margin v ≤ R) :
    ‖restoredCut s v-restoredCut s u‖ ≤ 3 * exp R * ‖v-u‖ := by
  have h₀ := margin_bound s hu u (by simp)
  have h₁ := margin_bound s hv v (by simp)
  rcases lt_or_ge ‖v-u‖ 1 with h|h
  · by_cases he : v = u
    · simp [he]
    have hp : 0 < ‖v-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    let f := fun z : ℂ => restoredCut s (u + z • (v-u))
    have hf : Differentiable ℂ f :=
      ((cut_regular s).differentiable (by decide)).comp (by fun_prop)
    have hz : f 0 = restoredCut s u := by simp [f]
    have ho : f 1 = restoredCut s v := by simp [f]
    have hb : MapsTo f (ball 0 ‖v-u‖⁻¹) (ball (f 0) (3*exp R)) := by
      intro z hz'
      have hn : ‖u + z • (v-u)-u‖ ≤ 1 := by
        rw [add_sub_cancel_left,norm_smul]
        rw [mem_ball_zero_iff,←one_div] at hz'
        exact ((lt_div_iff₀ hp).mp hz').le
      rw [mem_ball,dist_eq_norm,hz]
      apply (norm_sub_le ..).trans_lt
      exact (add_le_add (margin_bound s hu _ hn) h₀).trans_lt (by linarith [exp_pos R])
    have ho' : (1:ℂ) ∈ ball 0 ‖v-u‖⁻¹ := by
      rw [mem_ball_zero_iff,norm_one,←one_div,lt_div_iff₀ hp,one_mul]
      exact h
    have he' := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn hb ho'
    simpa only [hz,ho,dist_eq_norm,sub_zero,norm_one,div_inv_eq_mul,mul_one] using he'
  · exact (norm_sub_le ..).trans ((add_le_add h₁ h₀).trans (by
      nlinarith [exp_pos R,mul_le_mul_of_nonneg_left h (exp_pos R).le]))

theorem restored_lipschitz (hu : margin u ≤ R) (hv : margin v ≤ R) :
    ‖restoredHS v-restoredHS u‖ ≤ 3 * exp R * ‖v-u‖ := by
  have ht (x : TraceKernel I) : Tendsto (fun s => restoredCut s x) atTop (𝓝 (restoredHS x)) :=
    restored_cut_joint tendsto_id tendsto_const_nhds
  exact le_of_tendsto' ((ht v).sub (ht u)).norm (fun s => cut_lipschitz s hu hv)

end UV.WilsonCharge