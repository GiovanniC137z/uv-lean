import UV.ContinueSeamClockLimit
import UV.NeutralTipHardyGrid

/-! Critical inverse-square control on the constructed moving law. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter
open UV.OpticalPairVolume
open scoped ENNReal Topology

/-- The exponential at the full coefficient of the conjugated radial
potential is integrable on the constructed continuous path measure.
The bound uses the ground eigenvalue of the same radial operator. -/
theorem seam_neutral_hardy_bound {T : ℝ} (hT : 0 < T) :
    (∫⁻ r, ENNReal.ofReal (exp (∫ t in (0:ℝ)..T, 2 / (r.val t)^2))
      ∂neutralContinuousRadialLaw hT) ≤ ENNReal.ofReal (exp (T * neutralFrequency ^ 2)) := by
  have ms (h) : Measurable (neutralHardyStep h) := by unfold neutralHardyStep; fun_prop
  let F (x : ℝ) := 2 / x^2
  have cf : ContinuousOn F (Ioi 0) := continuousOn_const.div
    (continuousOn_id.pow 2) (fun _ h => (pow_pos (mem_Ioi.mp h) 2).ne')
  have cut (h x : ℝ) (_ : 0 < h) (_ : 0 < x) (hb : h * F x ≤ 1/16) :
      neutralHardyStep h x = h * F x := by
    unfold neutralHardyStep F
    rw [div_eq_mul_inv (2 : ℝ), min_eq_right]
    simpa only [F,div_eq_mul_inv (2 : ℝ)] using hb
  exact seam_grid_clock_limit hT neutralHardyStep ms F cf (by norm_num : (0:ℝ)<1/16)
    cut neutral_grid_hardy_bound

theorem seam_neutral_hardy_exponential {T : ℝ} (hT : 0 < T) :
    Integrable (fun r => exp (∫ t in (0:ℝ)..T, 2 / (r.val t)^2))
      (neutralContinuousRadialLaw hT) := by
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => exp_nonneg _)).mpr
    ((seam_neutral_hardy_bound hT).trans_lt ENNReal.ofReal_lt_top)⟩
  simp_rw [div_eq_mul_inv (2 : ℝ), intervalIntegral.integral_const_mul]
  exact (measurable_const.mul (measurable_clock hT.le)).exp.aestronglyMeasurable

end UV.SeamAngular
