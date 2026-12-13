import UV.ResumeSpectrumBulk
import UV.GeneralQED
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

noncomputable section
namespace UV.OpenedScalar
open MeasureTheory Set Real Filter RevisionSpectrum

def resolvent (x u : ℝ) := (√u*(x+u))⁻¹

theorem inverse_half {x : ℝ} (hx : 0<x) :
    IntegrableOn (resolvent x) (Ioi 0) ∧
    (∫ u in Ioi 0, resolvent x u) = π * x^(-(1/2):ℝ) := by
  have h (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      2*r*resolvent x (r^2) = 2*(r^2+(√x)^2)⁻¹ := by
    change 0<r at hr
    rw [resolvent,sqrt_sq hr.le,sq_sqrt hx.le,add_comm x]
    field_simp
  rw [integrableOn_square_substitution,← integral_square_substitution,
    setIntegral_congr_fun measurableSet_Ioi h,integral_const_mul,
    resumeCauchy_integral _ (sqrt_pos.mpr hx)]
  refine ⟨IntegrableOn.congr_fun ((resumeCauchy_integrable _ (sqrt_pos.mpr hx)).const_mul 2)
    (fun r hr => (h r hr).symm) measurableSet_Ioi,?_⟩
  rw [rpow_neg hx.le,←sqrt_eq_rpow]
  ring

theorem ports {x : ℝ} (hx : 0<x) :
    x*x^(-(5/2):ℝ)*x = x^(-(1/2):ℝ) := by
  rw [mul_comm x,←rpow_add_one hx.ne',←rpow_add_one hx.ne']
  norm_num

private theorem spectral_swap (ν : Measure ℝ) [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry f)) (g : ℝ → ℝ) (hi : Integrable g ν)
    (hf : ∀ᵐ x ∂ν, IntegrableOn (f x) (Ioi 0) ∧ (∀ t : ℝ, 0<t → 0≤f x t) ∧
      (∫ t in Ioi 0, f x t) = g x) :
    (∫ t in Ioi 0, ∫ x, f x t ∂ν) = ∫ x, g x ∂ν := by
  have h : Integrable (Function.uncurry f) (ν.prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hf.mono fun x hx => hx.1,hi.congr ?_⟩
    filter_upwards [hf] with x hx
    rw [←hx.2.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact (norm_of_nonneg (hx.2.1 t ht)).symm
  rw [←integral_integral_swap (f:=f) h]
  exact integral_congr_ae (hf.mono fun x hx => hx.2.2)

/-- Diagonal spectral forms on arbitrary test vectors, with the mass gap
of the shifted positive operator. Spectral support need not be bounded above. -/
theorem endpoint_forms (ν : Measure ℝ) [IsFiniteMeasure ν] {μ : ℝ} (hμ : 0<μ)
    (hs : ∀ᵐ x ∂ν, μ ≤ x) :
    (∫ x, x*x^(-(5/2):ℝ)*x ∂ν) = (∫ x, x^(-(1/2):ℝ) ∂ν) ∧
    (∫ x, x^(-(1/2):ℝ) ∂ν) =
      1/π * ∫ u in Ioi (0:ℝ), (√u)⁻¹ * ∫ x, (x+u)⁻¹ ∂ν := by
  refine ⟨integral_congr_ae (hs.mono fun x hx => ports (hμ.trans_le hx)),?_⟩
  have hi : Integrable (fun x : ℝ => x^(-(1/2):ℝ)) ν := by
    apply (integrable_const (μ^(-(1/2):ℝ))).mono' (by fun_prop)
    filter_upwards [hs] with x hx
    rw [norm_of_nonneg (rpow_nonneg (hμ.trans_le hx).le _)]
    exact rpow_le_rpow_of_nonpos hμ hx (by norm_num)
  have e := spectral_swap ν resolvent (by unfold Function.uncurry resolvent; fun_prop)
    _ (hi.const_mul π) (hs.mono fun x hx => by
      have h := hμ.trans_le hx
      exact ⟨(inverse_half h).1,fun t ht => by unfold resolvent; positivity,(inverse_half h).2⟩)
  unfold resolvent at e
  simp only [mul_inv,integral_const_mul] at e
  rw [e]
  field_simp

def duration (μ t : ℝ) := √(μ/π) * (t^((1:ℝ)/2-1)*exp (-(μ*t)))

theorem duration_mass {μ : ℝ} (hp : 0<μ) :
    IntegrableOn (duration μ) (Ioi 0) ∧ (∫ t in Ioi 0, duration μ t) = 1 := by
  unfold duration
  constructor
  · simpa only [rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(1:ℝ)/2-1) (p:=1) (by norm_num)
        le_rfl hp).const_mul (√(μ/π))
  rw [integral_const_mul,integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hp,
    Gamma_one_half_eq,←sqrt_eq_rpow,sqrt_div hp.le,one_div,sqrt_inv]
  field_simp

theorem heat_power {μ x : ℝ} (hp : 0<μ) (hx : 0≤x) :
    (∫ t in Ioi (0:ℝ), duration μ t * (4*π*t)^2 * exp (-(x*t))) =
    12*π^2*√μ * (x+μ)^(-(5/2):ℝ) := by
  have eq (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      duration μ t * (4*π*t)^2 * exp (-(x*t)) =
        (√(μ/π)*(4*π)^2) * (t^((5:ℝ)/2-1)*exp (-((x+μ)*t))) := by
    change 0<t at ht
    rw [duration,show (5:ℝ)/2-1=1/2-1+2 by norm_num,rpow_add ht,rpow_two,
      show -((x+μ)*t) = -(μ*t)+ -(x*t) by ring,exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi eq, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (add_pos_of_nonneg_of_pos hx hp),
    one_div,inv_rpow (by positivity),rpow_neg (by positivity),sqrt_div hp.le]
  have hg := Real.Gamma_nat_add_half 2
  norm_num at hg
  rw [hg]
  field_simp
  ring

/-- ν is the local spectral measure of the unshifted magnetic Laplacian.
The pinned heat-kernel formula and the unit bound on the Wilson average
supply the input on the diagonal. No finiteness of ν is imposed. -/
theorem pinned_diagonal (ν : Measure ℝ) [SFinite ν] {μ : ℝ} (hp : 0<μ)
    (hs : ∀ᵐ x ∂ν, 0≤x) (W : ℝ → ℝ)
    (hk : ∀ t : ℝ, 0<t → Integrable (fun x => exp (-(x*t))) ν ∧
      (∫ x, exp (-(x*t)) ∂ν) = (4*π*t)⁻¹^2 * W t ∧ W t ≤ 1) :
    (∫ t in Ioi 0, duration μ t * W t) =
      12*π^2*√μ * ∫ x, (x+μ)^(-(5/2):ℝ) ∂ν := by
  let f := fun x t : ℝ => duration μ t * (4*π*t)^2 * exp (-(x*t))
  have h (t : ℝ) (ht : 0<t) : (∫ x, f x t ∂ν) = duration μ t * W t := by
    unfold f
    rw [integral_const_mul,(hk t ht).2.1]
    field_simp
  have hi : Integrable (Function.uncurry f) (ν.prod (volume.restrict (Ioi 0))) := by
    have hm : Measurable (Function.uncurry f) := by unfold Function.uncurry f duration; fun_prop
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hk t ht).1.const_mul (duration μ t * (4*π*t)^2),?_⟩
    apply (duration_mass hp).1.mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    have hd : 0 ≤ duration μ t := by unfold duration; positivity
    have g (x : ℝ) : ‖f x t‖ = f x t := norm_of_nonneg (by unfold f; positivity)
    rw [norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    simp only [Function.uncurry,g,h t ht]
    exact mul_le_of_le_one_right hd (hk t ht).2.2
  rw [←setIntegral_congr_fun measurableSet_Ioi (fun t ht => h t ht),
    ←integral_integral_swap (f:=f) hi,←integral_const_mul]
  exact integral_congr_ae (hs.mono fun x hx => heat_power hp hx)
end UV.OpenedScalar
