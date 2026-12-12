import UV.SlabLogDensity
noncomputable section
namespace UV.SlabLog
open MeasureTheory Set Real

theorem half_nonpos {r : ℝ} (hr : 0 ≤ r) : halfLog r ≤ 0 := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,halfLog]
  rw [half_eq h]
  have hb : exp (-2*r) < 1 := exp_lt_one_iff.mpr (by linarith)
  exact sub_nonpos.mpr ((Real.log_nonpos (by linarith) (by linarith [exp_pos (-2*r)])).trans
    (Real.log_nonneg (by linarith [exp_pos (-2*r)])))

def contribution (p : ℝ × ScalarMomentum) := halfLog (p.1*‖p.2‖)/(2*π)^4

theorem norm_density {ℓ : ℝ} (hl : 0 < ℓ) :
    (∫ Q : ScalarMomentum, ‖contribution (ℓ,Q)‖) =
      (93*(riemannZeta 5).re/(1024*π^2))*(ℓ^4)⁻¹ := by
  have he : (fun Q : ScalarMomentum => ‖contribution (ℓ,Q)‖) =
      fun Q => -(halfLog (ℓ*‖Q‖)/(2*π)^4) := by
    funext Q
    exact Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (half_nonpos (by positivity : 0 ≤ ℓ*‖Q‖)) (by positivity))
  rw [he,integral_neg,integral_div,slab_density hl]
  ring

/-- All incidences in a ring use the same positive length. -/
theorem shared_length (ν : Measure ℝ) [SFinite ν] (h : ∀ᵐ ℓ ∂ν, 0 < ℓ) :
    Integrable contribution (ν.prod volume) ↔ Integrable (fun ℓ : ℝ => (ℓ^4)⁻¹) ν := by
  have hm : Measurable contribution := by unfold contribution halfLog; fun_prop
  have hi : ∀ᵐ x ∂ν, Integrable (fun y => contribution (x,y)) volume :=
    h.mono fun ℓ hl => (slab_integrable hl).div_const ((2*π)^4)
  rw [integrable_prod_iff hm.aestronglyMeasurable,and_iff_right hi]
  have hp : 0 < 93*(riemannZeta 5).re/(1024*π^2) := by have := zeta_pos; positivity
  refine Iff.trans (integrable_congr ?_) (integrable_const_mul_iff hp.ne'.isUnit _)
  exact h.mono fun ℓ hl => norm_density hl

end UV.SlabLog
