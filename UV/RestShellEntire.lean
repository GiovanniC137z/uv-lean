import UV.DiracCrossedMark
import UV.EvenDescent
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Analytic continuation in the squared radius of the actual A4 ball.
The centered cosine law is even, so its square descent is regular on
the whole complex plane, including the zero of the Ward quotient. -/
noncomputable section
namespace UV.RestShell
open MeasureTheory ProbabilityTheory Metric Set Complex Filter
open scoped Topology RealInnerProductSpace

abbrev BallSpace := WilsonBallSpace (Fin 248)
abbrev shell := wilsonBallMeasure (Fin 248)

def cosineLaw (z : ℂ) : ℂ := ∫ y : BallSpace, Complex.cos (z * (y 0 : ℂ)) ∂shell

theorem cosineLaw_even (z : ℂ) : cosineLaw (-z) = cosineLaw z := by
  simp [cosineLaw]

theorem cosineLaw_real (r : ℝ) : cosineLaw r = (DiracTransfer.ballMark r : ℂ) := by
  rw [DiracTransfer.ballMark, normal_shell_axis_cosine, cosineLaw, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp

theorem cosineLaw_entire : Differentiable ℂ cosineLaw := by
  intro z
  let F := fun (w : ℂ) (y : BallSpace) => Complex.cos (w * (y 0 : ℂ))
  let D := fun (w : ℂ) (y : BallSpace) => -Complex.sin (w * (y 0 : ℂ)) * (y 0 : ℂ)
  have cF : Continuous (Function.uncurry F) := by dsimp [F, Function.uncurry]; fun_prop
  have cD : Continuous (Function.uncurry D) := by dsimp [D, Function.uncurry]; fun_prop
  have compact := (isCompact_closedBall z 1).prod (isCompact_closedBall (0 : BallSpace) 1)
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn cF.continuousOn
  obtain ⟨C, hC⟩ := compact.exists_bound_of_continuousOn cD.continuousOn
  have support : ∀ᵐ y ∂shell, y ∈ closedBall (0 : BallSpace) 1 :=
    (ae_cond_mem measurableSet_ball).mono fun _ h => ball_subset_closedBall h
  have hi : Integrable (F z) shell := (integrable_const B).mono'
    (cF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (support.mono fun y hy => hB (z,y) ⟨mem_closedBall_self (by norm_num),hy⟩)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=shell) (x₀:=z) (F:=F) (F':=D)
    (by norm_num : (0:ℝ)<1) _ hi _ _ (integrable_const C) _).2.differentiableAt
  · exact Filter.Eventually.of_forall fun w => (cF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (cD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact support.mono fun y hy w hw => hC (w,y) ⟨ball_subset_closedBall hw,hy⟩
  · exact ae_of_all _ fun y w _ => by
      simpa [F,D] using (Complex.hasDerivAt_cos (w * (y 0 : ℂ))).comp w ((hasDerivAt_id w).mul_const (y 0 : ℂ))

def squaredMark (L : ℝ) (z : ℂ) := evenSquareDescent cosineLaw ((L : ℂ)^2*z)

theorem squaredMark_entire (L : ℝ) : Differentiable ℂ (squaredMark L) := by
  have descent : Differentiable ℂ (evenSquareDescent cosineLaw) := by
    intro z
    let R := ‖z‖+1
    have hr : 0<R := by dsimp [R]; positivity
    apply (evenSquareDescent_analyticOnNhd hr (fun w _ => cosineLaw_entire.analyticAt w)
      cosineLaw_even z ?_).differentiableAt
    rw [mem_ball,dist_zero_right]
    dsimp [R]; nlinarith [sq_nonneg ‖z‖,norm_nonneg z]
  exact descent.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => (L:ℂ)^2*z))

theorem squaredMark_real (L : ℝ) {x : ℝ} (hx : 0≤x) :
    squaredMark L x = (DiracTransfer.ballMark (L*Real.sqrt x) : ℂ) := by
  rw [squaredMark, ← cosineLaw_real]
  apply evenSquareDescent_eq_of_sq cosineLaw_even
  exact_mod_cast (by rw [mul_pow, Real.sq_sqrt hx] : (L*Real.sqrt x)^2=L^2*x)

@[simp] theorem squaredMark_zero (L : ℝ) : squaredMark L 0=1 := by
  simpa [DiracTransfer.ballMark_zero] using squaredMark_real L (x:=0) le_rfl

def wardQuotient (L : ℝ) := dslope (squaredMark L) 0

theorem wardQuotient_entire (L : ℝ) : Differentiable ℂ (wardQuotient L) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
    (squaredMark_entire L).differentiableOn)

theorem wardQuotient_spec (L : ℝ) (z : ℂ) :
    wardQuotient L 0 = deriv (squaredMark L) 0 ∧
    z * wardQuotient L z = squaredMark L z - 1 := by
  refine ⟨dslope_same _ _,?_⟩
  by_cases hz : z=0
  · simp [hz]
  · rw [wardQuotient,dslope_of_ne _ hz,slope_def_field,sub_zero,squaredMark_zero]
    field_simp

end UV.RestShell
