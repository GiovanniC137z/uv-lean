import UV.MagneticReturnFactor

/-! Duration averaging is performed before forming the shared
characteristic, including durations arbitrarily close to zero. -/
noncomputable section
open Filter Real MeasureTheory Set Bornology
open scoped Topology
namespace UV.MagneticReturn

def F := avg (fun x t => f (t*x))
def F1 := avg (fun x t => t*f1 (t*x))
def F2 := avg (fun x t => t^2*f2 (t*x))

theorem F_jet (x : ℝ) : HasDerivAt F (F1 x) x ∧ HasDerivAt F1 (F2 x) x := by
  obtain ⟨h0,h1,h2⟩ := factor_continuity
  constructor
  · refine avg_deriv (F:=fun x t => f (t*x)) (D:=fun x t => t*f1 (t*x))
      (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ x
    intro a t
    convert (factor_jet (t*a)).1.comp a ((hasDerivAt_id' a).const_mul t) using 1
    ring
  refine avg_deriv (F:=fun x t => t*f1 (t*x)) (D:=fun x t => t^2*f2 (t*x))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ x
  intro a t
  convert ((factor_jet (t*a)).2.comp a ((hasDerivAt_id' a).const_mul t)).const_mul t using 1
  ring

theorem F_zero : F 0 = 1 ∧ F1 0 = 0 ∧ F2 0 = -1/9 := by
  simp only [F,F1,F2,avg,mul_zero,factor_origin.1,factor_origin.2.1,factor_origin.2.2,
    avg_one,integral_zero,integral_mul_const,avg_square]
  norm_num

theorem F_bound (x : ℝ) : |F x| ≤ 1 := by
  have hf := factor_continuity.1
  unfold F avg
  conv_rhs => rw [←avg_one]
  refine avg_bound (f:=fun t => f (t*x)) (g:=fun _ => 1) (by fun_prop) continuous_const ?_
  intro t _
  exact (abs_of_pos (factor_bounds _).1).trans_le (factor_bounds _).2.1

theorem F_continuity : Continuous F ∧ Continuous F1 ∧ Continuous F2 := by
  have h := factor_continuity.2.2
  exact ⟨continuous_iff_continuousAt.mpr (fun x => (F_jet x).1.continuousAt),
    continuous_iff_continuousAt.mpr (fun x => (F_jet x).2.continuousAt),
    avg_continuous (F:=fun x t => t^2*f2 (t*x)) (by unfold Function.uncurry; fun_prop)⟩

theorem f_decay : Tendsto f (cobounded ℝ) (𝓝 0) := by
  have h : Tendsto card (cobounded ℝ) atTop := by
    refine tendsto_atTop_mono card_growth ?_
    simp_rw [← Real.norm_eq_abs,div_eq_inv_mul]
    exact tendsto_norm_cobounded_atTop.const_mul_atTop (by norm_num)
  exact tendsto_inv_atTop_zero.comp h

private theorem avg_decay {D : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry D))
    (hD : ∀ x t, t ∈ Ioc (0:ℝ) 1 → ‖D x t‖ ≤ 3*f (t*x)) :
    Tendsto (avg D) (cobounded ℝ) (𝓝 0) := by
  haveI : (cobounded ℝ).IsCountablyGenerated := by rw [←comap_norm_atTop]; infer_instance
  have hzero : (0:ℝ) = ∫ _ in Ioc (0:ℝ) 1, (0:ℝ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (F:=D) (fun _ => (3:ℝ))
    (.of_forall fun x => (avg_int h x).aestronglyMeasurable) (.of_forall fun x => ?_)
    (integrableOn_const (by simp)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hD x t ht).trans (mul_le_of_le_one_right (by norm_num) (factor_bounds _).2.1)
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with t ht
  have he : Tendsto (fun x => t*x) (cobounded ℝ) (cobounded ℝ) := by
    rw [←tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul,norm_of_nonneg ht.1.le]
    exact tendsto_norm_cobounded_atTop.const_mul_atTop ht.1
  have hf := (f_decay.comp he).const_mul 3
  rw [mul_zero] at hf
  exact squeeze_zero_norm' (.of_forall (fun x => hD x t ht)) hf

theorem F_decay :
    Tendsto F (cobounded ℝ) (𝓝 0) ∧ Tendsto F1 (cobounded ℝ) (𝓝 0) ∧
      Tendsto F2 (cobounded ℝ) (𝓝 0) := by
  obtain ⟨h0,h1,h2⟩ := factor_continuity
  unfold F F1 F2
  refine ⟨avg_decay (by unfold Function.uncurry; fun_prop) ?_,
    avg_decay (by unfold Function.uncurry; fun_prop) ?_,
    avg_decay (by unfold Function.uncurry; fun_prop) ?_⟩
  · intro x t _
    rw [norm_of_nonneg (factor_bounds _).1.le]
    linarith [(factor_bounds (t*x)).1]
  · intro x t ht
    rw [norm_mul,norm_of_nonneg ht.1.le,norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ?_
    linarith [(factor_bounds (t*x)).2.2.1,(factor_bounds (t*x)).1]
  intro x t ht
  rw [norm_mul,norm_of_nonneg (sq_nonneg t),norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans
    (factor_bounds _).2.2.2

end UV.MagneticReturn
