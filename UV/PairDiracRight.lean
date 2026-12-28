import UV.PairPlaneArgument
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! On the positive-real-part domain the two-record resolvent
admits a direct holomorphic estimate. No complex extension of
the original probability measure is needed. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Metric
variable {z : ℂ} {L : ℝ}

theorem right_dist {v d : ℝ} (hv : 0<v) (hz : d≤z.re) :
    d≤‖z+(v:ℂ)‖ := by
  have h := Complex.re_le_norm (z+(v:ℂ))
  rw [add_re,ofReal_re] at h
  linarith

theorem right_cost (d : ℕ) (hL : 0<L) {a : ℝ} (ha : 0<a) (hz : a≤z.re) :
    Integrable (resolvent d L z) dt ∧ ‖PhiC d L z‖ ≤ mass d L/a := by
  have hm : ∀ᵐ v ∂dt,‖resolvent d L z v‖ ≤ b d L v/a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [resolvent,norm_div,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1]
    exact div_le_div_of_nonneg_left (b_range d L v).1 ha (right_dist hv hz)
  have hi := (b_int d hL).integrable.div_const a
  refine ⟨hi.mono' (by apply Measurable.aestronglyMeasurable;unfold resolvent;fun_prop) hm,?_⟩
  rw [PhiC,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
  have he := norm_integral_le_of_norm_le hi hm
  rw [integral_div,b_mass d hL] at he
  exact he

theorem right_diff (d : ℕ) (hL : 0<L) (hz : 0<z.re) :
    DifferentiableAt ℂ (PhiC d L) z := by
  let g (y : ℂ) (v : ℝ) := -(b d L v:ℂ)/(y+(v:ℂ))^2
  have hx := half_pos hz
  have hdist {v : ℝ} (hv : 0<v) {y : ℂ} (hy : y∈ball z (z.re/2)) :
      z.re/2 ≤ ‖y+(v:ℂ)‖ := by
    apply right_dist hv
    rw [mem_ball,dist_comm,dist_eq_norm] at hy
    have h := Complex.re_le_norm (z-y)
    rw [sub_re] at h
    linarith
  have hd : HasDerivAt (fun y => ∫ v,resolvent d L y v ∂dt)
      (∫ v,g z v ∂dt) z := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=resolvent d L) (F':=g) hx (.of_forall fun _ => by
        apply Measurable.aestronglyMeasurable;unfold resolvent;fun_prop)
      (right_cost d hL hz le_rfl).1 (by
        apply Measurable.aestronglyMeasurable;unfold g;fun_prop) ?_
      ((b_int d hL).integrable.div_const ((z.re/2)^2)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      intro y hy
      unfold g
      rw [norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (b_range d L v).1,norm_pow]
      exact div_le_div_of_nonneg_left (b_range d L v).1 (by positivity)
        (pow_le_pow_left₀ hx.le (hdist hv hy) _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    intro y hy
    have hn := norm_pos_iff.mp (hx.trans_le (hdist hv hy))
    simpa only [g,resolvent,zero_mul,mul_one,zero_sub] using
      (hasDerivAt_const y (b d L v:ℂ)).div ((hasDerivAt_id' y).add_const (v:ℂ)) hn
  exact hd.differentiableAt.const_mul _

end UV.PairPlane.Diagonal
