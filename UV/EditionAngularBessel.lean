import UV.ContinueFiveBallPoisson
import UV.EditionAngular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The order-two circle mark in the angular superconvergence test.
The left member uses the repository's Poisson representation of Bessel J.
Two integrations by parts produce the different, integrable signed density. -/

noncomputable section
namespace UV.AngularWilson
open MeasureTheory Set Real Filter
open scoped Topology

def circleDensity (u : ℝ) := (2*u^2-1)/(π*√(1-u^2))

theorem circleDensity_integrable : IntervalIntegrable circleDensity volume (-1) 1 := by
  have h : IntervalIntegrable (fun u : ℝ => 1 / √(1-u^2)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    have hmeas := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      (s := Ioo (-1:ℝ) 1) measurableSet_Ioo
      (fun _ hu => (hasDerivAt_arcsin hu.1.ne' hu.2.ne).hasDerivWithinAt)
      (monotone_arcsin.monotoneOn _) (fun _ => (1:ℝ))
    have hi : IntegrableOn (fun _ => (1:ℝ)) (arcsin '' Ioo (-1:ℝ) 1) := by
      exact (integrableOn_const (s:=Icc (-(π/2)) (π/2)) (by simp)).mono_set
        (image_subset_iff.mpr fun u _ => ⟨neg_pi_div_two_le_arcsin u,arcsin_le_pi_div_two u⟩)
    simpa only [smul_eq_mul,mul_one] using hmeas.mp hi
  have e : circleDensity = fun x : ℝ => ((2*x^2-1)/π)*(1/√(1-x^2)) := by
    ext x
    simp [circleDensity,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  rw [e]
  exact h.continuousOn_mul (by fun_prop)

private def W (u : ℝ) := normalBallSectionWeight (3/2) u
private def V (u : ℝ) := u * √(1-u^2)
private theorem Wder {u : ℝ} (h : u ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt W (-3 * V u) u := by
  have hp : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]
  have d := ((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).pow 2)).rpow_const
    (p:=3/2) (Or.inl hp.ne')
  convert d using 1
  simp only [Pi.sub_apply,Pi.pow_apply]
  rw [show (3/2:ℝ)-1 = 1/2 by norm_num, ← sqrt_eq_rpow]
  unfold V
  ring

private theorem Vder {u : ℝ} (h : u ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt V (-π * circleDensity u) u := by
  have hp : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr h.2) (sub_pos.mpr h.1)]
  have d := (hasDerivAt_id' u).mul
    (((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_id' u).pow 2)).sqrt hp.ne')
  convert d using 1
  simp only [Pi.sub_apply,Pi.pow_apply]
  unfold circleDensity
  have hs := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le]
  ring

private theorem circle_cosine (z : ℝ) :
    normalBesselJPoisson 2 z =
      -(∫ u in (-1:ℝ)..1, circleDensity u * cos (z*u)) := by
  have hw : Continuous W := normal_section_weight_continuous (by norm_num)
  have hv : Continuous V := by unfold V; fun_prop
  have hz : Continuous (fun u => cos (z*u)) := by fun_prop
  have hs : Continuous (fun u => sin (z*u)) := by fun_prop
  have d1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) (u':=fun u => -3 * V u) (v':=fun u => z * cos (z*u))
    hw.continuousOn hs.continuousOn
    (fun u h => Wder (by simpa using h))
    (fun u _ => by simpa [mul_comm] using ((hasDerivAt_id' u).const_mul z).sin)
    ((continuous_const.mul hv).intervalIntegrable ..) ((continuous_const.mul hz).intervalIntegrable ..)
  have d2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) (u':=fun u => -π * circleDensity u) (v':=fun u => -z * sin (z*u))
    hv.continuousOn hz.continuousOn
    (fun u h => Vder (by simpa using h))
    (fun u _ => by simpa [mul_comm] using ((hasDerivAt_id' u).const_mul z).cos)
    (circleDensity_integrable.const_mul _) ((continuous_const.mul hs).intervalIntegrable ..)
  have hw1 : W 1 = 0 := by norm_num [W,normalBallSectionWeight,Real.zero_rpow]
  have hw2 : W (-1) = 0 := by norm_num [W,normalBallSectionWeight,Real.zero_rpow]
  have hv1 : V 1 = 0 := by norm_num [V]
  have hv2 : V (-1) = 0 := by norm_num [V]
  simp only [hw1,hw2,hv1,hv2,zero_mul,sub_zero,zero_sub,
    mul_left_comm (W _) z, mul_left_comm (V _) (-z),
    mul_assoc (-3:ℝ), mul_assoc (-π),intervalIntegral.integral_const_mul] at d1 d2
  have g : Gamma (2+1/2) = (3/4)*√π := by
    rw [show 2+1/(2:ℝ) = (1/2 + 1)+1 by norm_num, Gamma_add_one (by norm_num),
       Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  rw [normalBesselJPoisson, g, rpow_two,
    show (2-1/2:ℝ) = 3/2 by norm_num, show √π * (3/4*√π) = 3/4*π by
      nlinarith [sq_sqrt pi_pos.le]]
  change (z/2)^2 / (3/4*π) * (∫ u in (-1:ℝ)..1, W u * cos (z*u)) = _
  field_simp
  linear_combination 4*z*d1 - 12*d2


/-- Exact formula for real axial argument, including zero and both signs. -/
theorem circle_fourier (z : ℝ) :
    (normalBesselJPoisson 2 z : ℂ) =
      -(∫ u in (-1:ℝ)..1, mode z u * (circleDensity u : ℂ)) := by
  have hle : (-1:ℝ) ≤ 1 := by norm_num
  have hi : IntegrableOn (fun u => mode z u * (circleDensity u:ℂ)) (Ioc (-1:ℝ) 1) := by
    have hm := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp circleDensity_integrable
    exact hm.ofReal.bdd_mul (f:=mode z)
      ((show Continuous (mode z) by unfold mode; fun_prop).aestronglyMeasurable)
      ⟨1,fun _ => (Complex.norm_exp_ofReal_mul_I _).le⟩
  have hs : (∫ u in (-1:ℝ)..1, circleDensity u * sin (z*u)) = 0 := by
    have hh := intervalIntegral.integral_comp_neg
      (fun u => circleDensity u * sin (z*u)) (a:=(-1:ℝ)) (b:=1)
    simp only [show ∀ u, circleDensity (-u) = circleDensity u by
      intro u; simp [circleDensity], mul_neg, sin_neg, intervalIntegral.integral_neg, neg_neg] at hh
    linarith
  rw [circle_cosine, Complex.ofReal_neg, neg_inj, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hi, RCLike.re_eq_complex_re]
    simp only [mode, Complex.mul_re, Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp_rw [mul_comm (cos _) (circleDensity _)]
  · rw [← RCLike.im_eq_complex_im, ← integral_im hi, RCLike.im_eq_complex_im]
    rw [intervalIntegral.integral_of_le hle] at hs
    simp only [mode,Complex.mul_im,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    simpa only [mul_comm (circleDensity _) (sin _)] using hs.symm

end UV.AngularWilson
