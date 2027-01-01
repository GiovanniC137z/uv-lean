import UV.ContinueFiveBallSharp
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.Inversion

/-! Fourier inversion and the squared characteristic of the one-coordinate
marginal of the uniform ball in arbitrary dimension n = d + 2. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped Real FourierTransform ComplexConjugate InnerProductSpace

namespace UV.EditionParse

variable (d : ℕ)
def ratio := (volume (ball (0:NormalBall (d+1+1)) 1)).toReal⁻¹ *
  (volume.real (ball (0:NormalBall (d+1)) 1))
def α := ((d+1:ℕ) : ℝ)/2
def g (x : ℝ) := ratio d * (max (1-x^2) 0) ^ α d
def χ (a : ℝ) := (normalShellCharacteristic (EuclideanSpace.single (0:Fin (d+1+1)) a)).re
def G (x : ℝ) := (g d x : ℂ)

theorem g_cont : Continuous (g d) := by
  have ha : 0 ≤ α d := by unfold α; positivity
  unfold g
  exact continuous_const.mul ((Continuous.max (continuous_const.sub (continuous_id.pow 2))
    continuous_const).rpow_const (fun _ => Or.inr ha))

theorem g_bounds (x : ℝ) : 0 ≤ g d x ∧ g d x ≤ g d 0 := by
  have hr : 0 ≤ ratio d := by unfold ratio; positivity
  unfold g
  constructor
  · positivity
  · apply mul_le_mul_of_nonneg_left _ hr
    exact Real.rpow_le_rpow (le_max_right _ _)
      (by simp; nlinarith [sq_nonneg x]) (by unfold α; positivity)

theorem g_outside (x : ℝ) (hx : x ∉ Icc (-1:ℝ) 1) : g d x = 0 := by
  have h : 1-x^2 ≤ 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h|h <;> nlinarith
  rw [g,max_eq_right h,Real.zero_rpow (by unfold α; positivity),mul_zero]

theorem g_int : Integrable (g d) := by
  have h := (integrable_indicator_iff (μ := volume) measurableSet_Icc).mpr ((g_cont d).integrableOn_Icc (a:=(-1:ℝ)) (b:=1))
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · simp [hx]
  · simp [hx,g_outside d x hx]

theorem χ_integrable : Integrable (χ d) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_sharp (Fin (d+1+1)) (by simp)
  let r : ℝ := ((Fintype.card (Fin (d+1+1)):ℝ)+1)/2
  have hi : Integrable (fun t : ℝ => (1+‖t‖)^(-r)) :=
    integrable_one_add_norm (by simp [r]; linarith [Nat.cast_nonneg (α := ℝ) d])
  have hc : Continuous (fun y : ℝ => EuclideanSpace.single (0:Fin (d+1+1)) y) := by
    have e : (fun y : ℝ => EuclideanSpace.single (0:Fin (d+1+1)) y) =
        fun y : ℝ => y • EuclideanSpace.single (0:Fin (d+1+1)) (1:ℝ) := by
      ext y i
      simp [EuclideanSpace.single_apply]
    rw [e];fun_prop
  have hm : Continuous (χ d) := Complex.continuous_re.comp (normal_shell_characteristic_continuous.comp hc)
  apply (hi.const_mul C).mono' hm.aestronglyMeasurable
  filter_upwards with t
  have b := h (EuclideanSpace.single (0:Fin (d+1+1)) t)
  rw [EuclideanSpace.norm_single,div_eq_mul_inv,←Real.rpow_neg (by positivity)] at b
  exact (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans b)

theorem g_cos (t : ℝ) : (∫ x, g d x * Real.cos (t*x)) = χ d t := by
  rw [χ,normal_ball_axis_characteristic,normalBallCosine,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),←integral_Icc_eq_integral_Ioc,
    ←integral_const_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [g_outside d x hx,zero_mul] : ∀ x ∉ Icc (-1:ℝ) 1, g d x * Real.cos (t*x) = 0)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have h : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  simp only [g,ratio,max_eq_left h,mul_assoc]
  rfl

theorem g_mass : (∫ x, g d x) = 1 := by
  have hz : EuclideanSpace.single (0:Fin (d+1+1)) (0:ℝ) = 0 := by ext; simp [EuclideanSpace.single_apply]
  simpa [χ,hz,normalShellCharacteristic] using g_cos d 0

theorem axis_fourier (t : ℝ) : 𝓕 (G d) t = (χ d (2*π*t) : ℂ) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,←g_cos,←integral_complex_ofReal]
  let f := fun x : ℝ => Complex.exp (↑(-2 * π * x * t) * Complex.I) * G d x
  have hi : Integrable f := by
    apply (g_int d).norm.mono'
    · have hc := g_cont d
      unfold f G
      fun_prop
    · filter_upwards with x
      simp [f,G,Complex.norm_exp]
  have hs := integral_add hi hi.comp_neg
  rw [integral_neg_eq_self] at hs
  have he (x : ℝ) : f x + f (-x) = (↑(g d x * Real.cos (2*π*t*x)) : ℂ) +
      ↑(g d x * Real.cos (2*π*t*x)) := by
    have en : g d (-x) = g d x := by simp [g]
    unfold f G
    rw [en,show -2 * π * x * t = -(2*π*t*x) by ring,
        show -2 * π * -x * t = 2*π*t*x by ring]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,
      Real.cos_neg,Real.sin_neg] <;> ring
  simp only [he,←two_mul,integral_const_mul] at hs
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hs.symm


theorem χ_even (t : ℝ) : χ d (-t) = χ d t := by
  rw [←g_cos,←g_cos]
  simp only [neg_mul,Real.cos_neg]

private theorem periods {f : ℝ → ℝ} (hi : Integrable f)
    (he : ∀ t, f (-t) = f t) :
    (∫ t in Ioi 0, f t) = π * ∫ t, f (2*π*t) := by
  have q := integral_comp_neg_Ioi 0 f
  simp only [he,neg_zero] at q
  have c := integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) hi
  rw [compl_Ioi,←q] at c
  rw [Measure.integral_comp_mul_left f,abs_of_pos (by positivity : 0<(2*π)⁻¹),smul_eq_mul,←c]
  field_simp
  ring

theorem axis_integrable : Integrable (𝓕 (G d)) := by
  simp_rw [show 𝓕 (G d) = (fun t => (χ d (2*π*t):ℂ)) from funext (axis_fourier d)]
  exact ((integrable_comp_mul_left_iff (χ d) (by positivity : 2*π ≠ 0)).mpr (χ_integrable d)).ofReal

theorem axis_inversion : (∫ t in Ioi 0, χ d t) = π * g d 0 := by
  have hg : Integrable (G d) := (g_int d).ofReal
  have hc : Continuous (G d) := Complex.continuous_ofReal.comp (g_cont d)
  have h := hg.fourier_inversion (axis_integrable d) (hc.continuousAt (x:=0))
  rw [Real.fourierIntegralInv_eq'] at h
  simp only [inner_zero_right,zero_mul,mul_zero,Complex.ofReal_zero,Complex.exp_zero,one_smul,
    axis_fourier,integral_complex_ofReal,G,Complex.ofReal_inj] at h
  rw [periods (χ_integrable d) (χ_even d),h]

theorem χ_square_int : Integrable (fun t => χ d t ^ 2) := by
  apply (χ_integrable d).norm.mono' ((χ_integrable d).aestronglyMeasurable.pow 2)
  filter_upwards with t
  rw [Pi.pow_apply,norm_pow,sq]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _))

theorem axis_parseval : (∫ t in Ioi 0, χ d t^2) = π * ∫ x, g d x^2 := by
  have hg : Integrable (G d) := (g_int d).ofReal
  have hc : Continuous (G d) := Complex.continuous_ofReal.comp (g_cont d)
  have inv := hc.fourier_inversion hg (axis_integrable d)
  have back (x : ℝ) : 𝓕 (𝓕 (G d)) x = G d x := by
    have h := congrFun inv (-x)
    rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,neg_neg] at h
    simpa only [G,g,neg_sq] using h
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hg (axis_integrable d)
  rw [flip_innerₗ] at h
  change (∫ ξ, 𝓕 (G d) ξ * 𝓕 (G d) ξ) = ∫ x, G d x * 𝓕 (𝓕 (G d)) x at h
  simp only [back,axis_fourier,G,←Complex.ofReal_pow,←sq,integral_complex_ofReal,Complex.ofReal_inj] at h
  rw [periods (χ_square_int d) (by intro t; rw [χ_even]),h]


theorem axis_square_bound : (∫ x, g d x ^ 2) ≤ g d 0 := by
  have hi := (g_int d).bdd_mul (g_int d).aestronglyMeasurable
    ⟨g d 0,fun x => (Real.norm_of_nonneg (g_bounds d x).1).le.trans (g_bounds d x).2⟩
  simp only [sq]
  refine (integral_mono hi ((g_int d).const_mul (g d 0))
    (fun x => mul_le_mul_of_nonneg_right (g_bounds d x).2 (g_bounds d x).1)).trans_eq ?_
  rw [integral_const_mul,g_mass,mul_one]

theorem axis_positive :
    (∫ t in Ioi 0, (2*χ d t - χ d t^2)) =
      π * (2*g d 0 - ∫ x in Icc (-1:ℝ) 1, g d x^2) ∧
    0 < π * (2*g d 0 - ∫ x in Icc (-1:ℝ) 1, g d x^2) := by
  have he : (∫ x in Icc (-1:ℝ) 1, g d x^2) = ∫ x, g d x^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [g_outside d x hx]
  rw [he,integral_sub ((χ_integrable d).const_mul 2).integrableOn (χ_square_int d).integrableOn,
    integral_const_mul,axis_inversion,axis_parseval]
  constructor
  · ring
  · have h : 0 < g d 0 := by
      by_contra! hn
      have hz (x : ℝ) : g d x = 0 := le_antisymm ((g_bounds d x).2.trans hn) (g_bounds d x).1
      have h1 := g_mass d
      simp [hz] at h1
    exact mul_pos Real.pi_pos (by linarith [axis_square_bound d])

end UV.EditionParse
