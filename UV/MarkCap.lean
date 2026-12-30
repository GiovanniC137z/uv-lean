import UV.MarkVertical

/-! The native cap has positive probability and continuation is entire. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


open UV.RestShell ProbabilityTheory Metric MeasureTheory.Measure

theorem cap_pos : 0<shell.real cap := by
  have hc : IsOpen cap := isOpen_lt continuous_const (by fun_prop : Continuous (fun y : BallSpace => |y 0|))
  have hn : (ball (0:BallSpace) 1 ∩ cap).Nonempty := by
    refine ⟨EuclideanSpace.single (0:Fin 248) (3/4),?_,?_⟩
    · norm_num [Metric.mem_ball,EuclideanSpace.norm_single]
    · norm_num [cap,EuclideanSpace.single_apply]
  suffices h : shell cap ≠ 0 from ENNReal.toReal_pos h (measure_ne_top shell _)
  rw [shell,wilsonBallMeasure,cond_apply' hc.measurableSet]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr measure_ball_ne_top)
    ((isOpen_ball.inter hc).measure_pos volume hn).ne'

theorem continued_entire : Differentiable ℂ continued :=
  (squaredMark_entire 1).comp (by fun_prop : Differentiable ℂ (fun z : ℂ => 4*z*(z-1)))

end UV.MarkThreshold
