import UV.ContinueCurvatureGaussian
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Gaussian photon sources multiplied by interacting open coefficients. -/

noncomputable section
open MeasureTheory Real Filter ProbabilityTheory Set
open scoped Topology NNReal
namespace UV.HeatLinkProbe

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

def marked (a : Y → ℂ) (L : Y → ℝ) (n : ℕ) (z : ℂ) (y : Y) :=
  a y * (L y : ℂ)^n * Complex.exp (z*(L y : ℂ))

omit [MeasurableSpace Y] in
private theorem marked_bound (a : Y → ℂ) (L : Y → ℝ) (n : ℕ) (z : ℂ) (K : ℝ)
    (hz : ‖z‖≤K) (y : Y) :
    ‖marked a L n z y‖ ≤ (n.factorial:ℝ)*(‖a y‖*exp ((K+1)*|L y|)) := by
  have hp : |L y|^n ≤ (n.factorial:ℝ)*exp |L y| := by
    have h := (div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos : (0:ℝ)<n.factorial)).mp
      (Real.pow_div_factorial_le_exp _ (abs_nonneg (L y)) n)
    simpa only [mul_comm] using h
  have hz' : (z*(L y:ℂ)).re ≤ K*|L y| := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  simp only [marked,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  calc
    _ ≤ (‖a y‖*((n.factorial:ℝ)*exp |L y|))*exp (K*|L y|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (exp_le_exp.mpr hz') (exp_pos _).le (by positivity)
    _ = _ := by rw [add_mul,one_mul,exp_add]; ring

theorem marked_hasDerivAt {a : Y → ℂ} {L : Y → ℝ}
    (ha : AEStronglyMeasurable a μ) (hL : Measurable L)
    (hcap : ∀ c : ℝ, 0≤c → Integrable (fun y => ‖a y‖*exp (c*|L y|)) μ)
    (n : ℕ) (z : ℂ) : HasDerivAt (fun t => ∫ y, marked a L n t y ∂μ)
      (∫ y, marked a L (n+1) z y ∂μ) z := by
  have hme (k : ℕ) (t : ℂ) : AEStronglyMeasurable (marked a L k t) μ := by
    have hl := Complex.continuous_ofReal.measurable.comp hL
    exact (ha.mul (hl.pow_const k).aestronglyMeasurable).mul
      (Complex.continuous_exp.measurable.comp (hl.const_mul t)).aestronglyMeasurable
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := marked a L n)
    (F' := marked a L (n+1)) (ε := (1:ℝ)) (bound := fun y => ((n+1).factorial:ℝ)*
      (‖a y‖*exp ((‖z‖+1+1)*|L y|))) one_pos (.of_forall (hme n)) ?_ (hme _ z) ?_ ?_ ?_).2
  · exact ((hcap (‖z‖+1) (by positivity)).const_mul (n.factorial:ℝ)).mono'
      (hme n z) (ae_of_all _ (marked_bound a L n z ‖z‖ le_rfl))
  · exact ae_of_all _ fun y t ht => marked_bound a L (n+1) t (‖z‖+1)
      (norm_le_norm_add_const_of_dist_le (Metric.mem_ball.mp ht).le) y
  · exact (hcap _ (by positivity)).const_mul _
  · refine ae_of_all _ fun y t _ => ?_
    have h := (((hasDerivAt_id t).mul_const (L y:ℂ)).cexp).const_mul (a y*(L y:ℂ)^n)
    convert h using 1
    simp [marked,pow_succ]
    ring

theorem source_derivatives {a : Y → ℂ} {L : Y → ℝ}
    (ha : AEStronglyMeasurable a μ) (hL : Measurable L)
    (hcap : ∀ c : ℝ, 0≤c → Integrable (fun y => ‖a y‖*exp (c*|L y|)) μ) :
    let F := fun z => ∫ y, marked a L 0 z y ∂μ
    Differentiable ℂ F ∧ ∀ n, iteratedDeriv n F = fun z => ∫ y, marked a L n z y ∂μ := by
  constructor
  · exact fun z => (marked_hasDerivAt ha hL hcap 0 z).differentiableAt
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun z => (marked_hasDerivAt ha hL hcap n z).deriv

theorem gaussian_exp_abs {Y : Type*} [MeasurableSpace Y] {P : Measure Y} {L : Y → ℝ}
    (hL : Measurable L) {v : ℝ≥0} (hLaw : P.map L=gaussianReal 0 v) (c : ℝ) :
    Integrable (fun y => exp (c*|L y|)) P := by
  have he (d : ℝ) : Integrable (fun y => exp (d*L y)) P := by
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ => exp (d*x)) (P.map L))
      hL.aemeasurable).mp
    rw [hLaw]
    exact integrable_exp_mul_gaussianReal d
  apply ((he c).add (he (-c))).mono' (by fun_prop)
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le]
  change _ ≤ exp (c*L y)+exp (-c*L y)
  rcases le_total 0 (L y) with h|h
  · rw [abs_of_nonneg h]; linarith [exp_pos (-c*L y)]
  · rw [abs_of_nonpos h, mul_neg,neg_mul]; linarith [exp_pos (c*L y)]

end UV.HeatLinkProbe
