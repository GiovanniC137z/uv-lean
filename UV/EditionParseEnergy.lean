import UV.EditionParseMoment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Real.Pi.Bounds

/-! A direct nonnegative primitive for the first radial moment of the
248-ball characteristic. This avoids numerical quadrature and floating
point estimates in the strict bound on M₁. -/
noncomputable section
namespace UV.EditionParse
open Real MeasureTheory Set Filter
open scoped ENNReal

def v (t : ℝ) := ratio 246 * normalBallCosineSlope (α 246) t
def a (t : ℝ) := ratio 246 * normalBallCosineCurvature (α 246) t

theorem axis_ode (t : ℝ) :
    HasDerivAt (χ 246) (v t) t ∧ HasDerivAt v (a t) t ∧
    t * (a t + χ 246 t) + 249 * v t = 0 := by
  have ha : 0 ≤ α 246 := by unfold α; positivity
  have he : χ 246 = fun y => ratio 246 * normalBallCosine (α 246) y :=
    funext fun y => normal_ball_axis_characteristic 246 y
  have hd := normal_ball_cosine_derivatives ha t
  rw [he]
  refine ⟨hd.1.const_mul _,hd.2.const_mul _,?_⟩
  have h := normal_ball_cosine_ode ha t
  rw [show 2 * (α 246 + 1) = 249 by norm_num [α]] at h
  unfold a v
  linear_combination ratio 246 * h

def radialEnergy (t : ℝ) :=
  ((t*v t + 248*χ 246 t)^2 + (t*χ 246 t)^2)/494

theorem radial_deriv (t : ℝ) : HasDerivAt radialEnergy (-(t * χ 246 t ^ 2)) t := by
  obtain ⟨hf,hv,h⟩ := axis_ode t
  have hu := ((hasDerivAt_id' t).mul hv).add (hf.const_mul 248)
  have hw := (hasDerivAt_id' t).mul hf
  convert (((hu.pow 2).add (hw.pow 2)).div_const 494) using 1
  norm_num
  linear_combination -(t * v t + 248 * χ 246 t) / 247 * h

theorem radial_budget (T : ℝ) : (∫ t in (0:ℝ)..T,t*χ 246 t ^ 2) ≤ 125 := by
  have hc : Continuous (χ 246) := continuous_iff_continuousAt.mpr
    (fun t => (axis_ode t).1.continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=T)
    (fun t _ => radial_deriv t)
    ((by fun_prop : Continuous (fun t => -(t * χ 246 t ^ 2))).intervalIntegrable 0 T)
  have hz : χ 246 0 = 1 := by simpa using (g_cos 246 0).symm.trans (by simpa using g_mass 246)
  rw [intervalIntegral.integral_neg] at h
  have hp : 0 ≤ radialEnergy T := by unfold radialEnergy; positivity
  have h0 : radialEnergy 0 ≤ 125 := by norm_num [radialEnergy,hz]
  linarith

theorem radial_integral :
    IntegrableOn (fun t => t*χ 246 t ^ 2) (Ioi 0) ∧
    (∫ t in Ioi 0,t*χ 246 t ^ 2) ≤ 125 := by
  have hc : Continuous (χ 246) := continuous_iff_continuousAt.mpr
    (fun t => (axis_ode t).1.continuousAt)
  have hd : Continuous (fun t => t*χ 246 t ^ 2) := by fun_prop
  have hi : IntegrableOn (fun t => t*χ 246 t ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 125 0
      (fun i => (hd.intervalIntegrable 0 i).1) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    have h := radial_budget T
    rw [intervalIntegral.integral_of_le hT] at h
    rw [intervalIntegral.integral_of_le hT]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioc ?_)) h
    intro t ht
    exact Real.norm_of_nonneg (mul_nonneg ht.1.le (sq_nonneg _))
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
    (Eventually.of_forall radial_budget)⟩


theorem weighted_integral :
    IntegrableOn (fun y => (2+y)*χ 246 y^2) (Ioi 0) ∧
    (∫ y in Ioi 0,(2+y)*χ 246 y^2) ≤ 170 := by
  have hi : IntegrableOn (fun y => (2+y)*χ 246 y^2) (Ioi 0) := by
    simp_rw [add_mul]
    exact ((χ_square_int 246).integrableOn.const_mul 2).add radial_integral.1
  refine ⟨hi,?_⟩
  let s := Ioc (0:ℝ) 10
  let c := fun _ : ℝ => (2:ℝ)
  have ms : MeasurableSet s := measurableSet_Ioc
  have ic : IntegrableOn (s.indicator c) (Ioi 0) :=
    ((integrable_indicator_iff ms).mpr (integrableOn_const (by simp [s]))).integrableOn
  have h := radial_integral.1.const_mul (6/5)
  have hp (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      (2+y)*χ 246 y^2 ≤ s.indicator c y + (6/5)*(y*χ 246 y^2) := by
    by_cases hb : y ≤ 10
    · rw [indicator_of_mem (show y ∈ s from ⟨hy,hb⟩)]
      have hu : |χ 246 y| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)
      have hy' := mem_Ioi.mp hy
      unfold c
      nlinarith [sq_le_sq.mpr (show |χ 246 y| ≤ |(1:ℝ)| by simpa using hu),
        mul_nonneg hy'.le (sq_nonneg (χ 246 y))]
    · rw [indicator_of_notMem (show y ∉ s from fun h => hb h.2)]
      nlinarith [mul_nonneg (show 0 ≤ y-10 by linarith) (sq_nonneg (χ 246 y))]
  refine (setIntegral_mono_on hi (ic.add h) measurableSet_Ioi hp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ic h,setIntegral_indicator ms,inter_eq_right.mpr (show s ⊆ Ioi (0:ℝ) from
    fun _ hx => hx.1), integral_const_mul]
  unfold c s
  rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul]
  norm_num
  linarith [radial_integral.2]

/-- The two inequalities of display 989, with no numerical quadrature.
The first integral is the positive spectral first moment for any
nonnegative Dirac density bounded by the stated universal ceiling. -/
theorem first_moment_strict {m : ℝ} (hm : 0 < m)
    {ρ : ℝ → ℝ} (hρ : ∀ s, 4*m^2 < s → ρ s ≤ 1/(12*π^2)) :
    (∫⁻ s in Ioi (4*m^2), ENNReal.ofReal (s * ρ s * χ 246 (argument m s)^2)) ≤
      ENNReal.ofReal (m^4/(3*π^2) * ∫ y in Ioi 0,(2+y)*χ 246 y^2) ∧
    m^4/(3*π^2) * (∫ y in Ioi 0,(2+y)*χ 246 y^2) < 9*m^4 := by
  constructor
  · rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal weighted_integral.1]
    · exact first_moment hm hρ
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' := mem_Ioi.mp hy
      positivity
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left weighted_integral.2 (by positivity))
    have h : 170 < 27*π^2 := by nlinarith [Real.pi_gt_three]
    field_simp
    linarith

end UV.EditionParse
