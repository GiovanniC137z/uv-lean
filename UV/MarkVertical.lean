import UV.MarkAverage

/-! True continuation of the native charged-shell form factor at the complex midpoint, with a cap lower bound. -/
noncomputable section
namespace UV.MarkThreshold
open MeasureTheory Real Set Filter UV.MeasuredFinish UV.DiracTransfer
open scoped Topology ENNReal
variable {t : ℝ}


open UV.RestShell ProbabilityTheory
def continued (τ : ℂ) := squaredMark 1 (4*τ*(τ-1))
def cap : Set BallSpace := {w | 1/2< |w 0|}

theorem vertical (y : ℝ) :
    let d := √(1/4+y^2)
    continued (1/2+Complex.I*y)=((∫ w : BallSpace,cosh (2*w 0*d) ∂shell : ℝ):ℂ) ∧
    shell.real cap*cosh d ≤ ∫ w : BallSpace,cosh (2*w 0*d) ∂shell := by
  intro d
  have h0 : 0≤d := sqrt_nonneg _
  have hd : d^2=1/4+y^2 := sq_sqrt (by positivity)
  constructor
  · unfold continued squaredMark
    rw [evenSquareDescent_eq_of_sq cosineLaw_even (t:=((2*d:ℝ):ℂ)*Complex.I) (by
      push_cast
      have h : (d:ℂ)^2=1/4+(y:ℂ)^2 := by
        have j := congrArg Complex.ofReal hd
        push_cast at j
        exact j
      linear_combination -4*h + (4*(d:ℂ)^2-4*(y:ℂ)^2)*Complex.I_sq)]
    rw [cosineLaw,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with w
    rw [show ((2*d:ℝ):ℂ)*Complex.I*(w 0:ℂ)=((2*w 0*d:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.cos_mul_I,Complex.ofReal_cosh]
  · have hs : MeasurableSet cap := measurableSet_lt measurable_const (by fun_prop : Measurable (fun w : BallSpace => |w 0|))
    have hf : Integrable (fun w : BallSpace => cosh (2*w 0*d)) shell := by
      refine (integrable_const (cosh (2*d))).mono' ((Real.continuous_cosh.comp (by fun_prop : Continuous (fun w : BallSpace => 2*w 0*d))).aestronglyMeasurable) ?_
      have hw : ∀ᵐ w ∂shell, ‖w‖<1 := by
        simpa [Metric.mem_ball] using (ae_cond_mem (μ:=(volume : Measure BallSpace))
          (s:=Metric.ball (0:BallSpace) 1) measurableSet_ball)
      filter_upwards [hw] with w hw
      have hx : |w 0|≤1 := (Real.norm_eq_abs _).symm.le.trans ((PiLp.norm_apply_le w 0).trans hw.le)
      rw [norm_of_nonneg (cosh_pos _).le,cosh_le_cosh,abs_mul,abs_mul,abs_mul,
        abs_of_nonneg h0,abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith
    rw [←smul_eq_mul,←setIntegral_const,←integral_indicator hs]
    apply integral_mono ((integrable_const _).indicator hs) hf
    intro w
    by_cases hw : w∈cap
    · rw [indicator_of_mem hw,cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg h0,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hw' : 1/2< |w 0| := hw
      nlinarith
    · rw [indicator_of_notMem hw]
      exact (cosh_pos _).le

end UV.MarkThreshold
