import UV.ParityAnalyticDuhamel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation on compact heat windows with a merely integrable
signed weight. The simultaneous bound comes from continuity on a
rectangle and is independent of the source in a neighborhood. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {l r : ℝ} {w : ℝ → ℝ} (hw : IntegrableOn w (Icc l r))

def window (w : ℝ → ℝ) (l r : ℝ) (g : ℝ → ℝ) := ∫ t in Icc l r,w t*g t

include hw

theorem window_int {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t => w t*g t) (Icc l r) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_bound_of_continuousOn hg.continuousOn
  apply (hw.norm.mul_const C).mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)

theorem window_derivative {g h : ℝ → ℝ → ℝ}
    (hc : ∀ x,Continuous (g x)) (hd : Continuous (Function.uncurry h))
    (hv : ∀ x t,HasDerivAt (fun y => g y t) (h x t) x) :
    HasDerivAt (fun x => window w l r (g x)) (window w l r (h 0)) 0 := by
  have hk := (isCompact_closedBall (0:ℝ) 1).prod (isCompact_Icc (a:=l) (b:=r))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd.continuousOn
  have he : Continuous (h 0) := hd.comp (f:=fun t => ((0:ℝ),t)) (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Icc l r))
    (F:=fun x t => w t*g x t) (F':=fun x t => w t*h x t)
    (bound:=fun t => ‖w t‖*C) (show (0:ℝ)<1 from zero_lt_one)
    (.of_forall fun x => (window_int hw (hc x)).aestronglyMeasurable)
    (window_int hw (hc 0)) (window_int hw he).aestronglyMeasurable ?_
    (hw.norm.mul_const C) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hC (x,t) ⟨Metric.ball_subset_closedBall hx,ht⟩) (norm_nonneg _)
  exact .of_forall fun t x _ => (hv x t).const_mul (w t)

end UV.ParityFinish
