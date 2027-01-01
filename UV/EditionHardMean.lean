import UV.EditionHardBubble
import UV.EditionHardMarks
import UV.RestShellEntire
import UV.BallOverlapJets
import Mathlib.Analysis.Complex.RealDeriv

/-! The two contributions to the zero-transfer derivative in units
m = L = 1. W is the real restriction of the entire squared-argument
248-ball transform. No square-root derivative at zero is used. -/
noncomputable section
namespace UV.EditionHard
open MeasureTheory Set Real

def pair := ∫ t in Ioi (1:ℝ), 2/t^3 * ((∫ x in Ioi (0:ℝ), x * averaged 1 x)
  - (∫ x in Ioi (0:ℝ), x * averaged (1+t) x))

theorem pair_value : pair = -8/15*(1-log 2) := by
  trans ∫ t in Ioi (1:ℝ), (-4/15)*(2/t^3*(t/(1+t)))
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0<t := zero_lt_one.trans ht
    dsimp only
    rw [radial_integral zero_lt_one,radial_integral (by positivity)]
    field_simp
    ring
  · rw [integral_const_mul,exit_integral]
    ring

open UV.EditionParse

theorem curvature : a 0 = -1/250 := by
  have hz : χ 246 0 = 1 := by simpa using (g_cos 246 0).symm.trans (by simpa using g_mass 246)
  have da : HasDerivAt a (ratio 246 * BallOverlap.third (α 246) 0) 0 :=
    (BallOverlap.jets (show 0≤α 246 by norm_num [α]) 0).1.const_mul _
  obtain ⟨dχ,dv,_⟩ := axis_ode 0
  have d := ((hasDerivAt_id' (0:ℝ)).mul (da.add dχ)).add (dv.const_mul 249)
  have g : HasDerivAt (fun t => t*(a t+χ 246 t)+249*v t) 0 0 := by
    rw [show (fun t => t*(a t+χ 246 t)+249*v t) = fun _ => (0:ℝ) from
      funext fun t => (axis_ode t).2.2]
    exact hasDerivAt_const ..
  have h := d.unique g
  simp only [Pi.add_apply,hz] at h
  linarith

def W (x : ℝ) := (RestShell.squaredMark 1 x).re
def W₁ (x : ℝ) := (deriv (RestShell.squaredMark 1) x).re

theorem W_sq (t : ℝ) : W (t^2) = χ 246 t := by
  rw [W, RestShell.squaredMark_real 1 (sq_nonneg t),Real.sqrt_sq_eq_abs,one_mul,Complex.ofReal_re]
  change χ 246 |t| = _
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,χ_even]

theorem W_deriv : HasDerivAt W (-1/500) 0 := by
  have h := RestShell.squaredMark_entire 1
  have d (x : ℝ) : HasDerivAt W (W₁ x) x := (h x).hasDerivAt.real_of_complex
  have sq (t : ℝ) : HasDerivAt (fun u : ℝ => u^2) (2*t) t := by
    simpa using (hasDerivAt_id' t).pow 2
  have e : (fun t => W₁ (t^2) * (2*t)) = v := by
    funext t
    have h₁ := (d (t^2)).comp t (sq t)
    rw [show W ∘ (fun u : ℝ => u^2) = χ 246 from funext W_sq] at h₁
    exact h₁.unique (axis_ode t).1
  have dd : HasDerivAt W₁ (deriv (deriv (RestShell.squaredMark 1)) ((↑((0:ℝ)^2)):ℂ)).re ((0:ℝ)^2) :=
    (h.analyticAt _).deriv.differentiableAt.hasDerivAt.real_of_complex
  have h₂ := (dd.comp (h:=fun u : ℝ => u^2) 0 (sq 0)).mul ((hasDerivAt_id' (0:ℝ)).const_mul 2)
  change HasDerivAt (fun t => W₁ (t^2) * (2*t)) _ _ at h₂
  rw [e] at h₂
  have h₃ := h₂.unique (axis_ode 0).2.1
  norm_num [curvature,Function.comp_def] at h₃
  rw [show (-1/500:ℝ) = W₁ 0 by linarith]
  exact d 0

/-- Both products have a second squared argument vanishing to order two. -/
def product (Λ : ℝ → ℝ) (X : ℝ) := W (X*(1+X/4)) * W (X^2 * Λ X)

theorem product_deriv {Λ : ℝ → ℝ} (h : DifferentiableAt ℝ Λ 0) :
    HasDerivAt (product Λ) (-1/500) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have dh : HasDerivAt (fun X : ℝ => X*(1+X/4)) 1 0 := by
    simpa using d.mul ((d.div_const 4).const_add 1)
  have dk : HasDerivAt (fun X : ℝ => X^2 * Λ X) 0 0 := by
    simpa using (d.pow 2).mul h.hasDerivAt
  have l := (show HasDerivAt W (-1/500) (0*(1+0/4)) by simpa using W_deriv).comp
    (h:=fun X : ℝ => X*(1+X/4)) 0 dh
  have r := (show HasDerivAt W (-1/500) (0^2 * Λ 0) by simpa using W_deriv).comp
    (h:=fun X : ℝ => X^2 * Λ X) 0 dk
  convert l.mul r using 1
  simp [W]

/-- Zero and first moments for the normalized rooted response. Here B is the
subtracted bubble divided by X, R includes the scalar contact and J is the
shifted chord divided by X. The integration variable carries the radial,
angular and signed mass-pair parameters. -/
def rooted (Λ B J : ℝ → ℝ) (R X : ℝ) :=
  (product Λ X)^2 * (B X + R) + 8*product Λ X * J X

theorem rooted_at_zero (Λ B J : ℝ → ℝ) (R : ℝ) :
    rooted Λ B J R 0 = B 0 + R + 8*J 0 := by simp [rooted,product,W]

theorem rooted_deriv {Λ B J : ℝ → ℝ} (R : ℝ)
    (hl : DifferentiableAt ℝ Λ 0) (hb : DifferentiableAt ℝ B 0)
    (hj : DifferentiableAt ℝ J 0) :
    deriv (rooted Λ B J R) 0 =
      deriv B 0 - rooted Λ B J R 0 / 250 + (8*deriv J 0 + (8/500)*J 0) := by
  have hp := product_deriv hl
  have h := ((hp.pow 2).mul (hb.hasDerivAt.add_const R)).add
    ((hp.const_mul 8).mul hj.hasDerivAt)
  unfold rooted
  rw [show deriv (fun X => (product Λ X)^2 * (B X + R) + 8*product Λ X * J X) 0 = _
    from h.deriv]
  simp [product,W]
  ring

/-- Use the strip differentiation and signed chord translation identities
from the text. The second bubble coefficient integral is supplied by the
single-reference angular mean and the subsequent signed pairing. -/
theorem signed_slope {ι : Type*} [MeasurableSpace ι] (μ : Measure ι)
    (Λ B J : ι → ℝ → ℝ) (R : ι → ℝ) (F : ℝ → ℝ)
    (hl : ∀ i, DifferentiableAt ℝ (Λ i) 0)
    (hb : ∀ i, DifferentiableAt ℝ (B i) 0) (hj : ∀ i, DifferentiableAt ℝ (J i) 0)
    (h0 : 16*π^2*F 0 = ∫ i, rooted (Λ i) (B i) (J i) (R i) 0 ∂μ)
    (hd : 16*π^2*deriv F 0 = ∫ i, deriv (rooted (Λ i) (B i) (J i) (R i)) 0 ∂μ)
    (hi : Integrable (fun i => rooted (Λ i) (B i) (J i) (R i) 0) μ)
    (hiB : Integrable (fun i => deriv (B i) 0) μ)
    (hiJ : Integrable (fun i => J i 0) μ)
    (hiJ' : Integrable (fun i => deriv (J i) 0) μ)
    (hJ : (∫ i, J i 0 ∂μ) = 0) (hJ' : (∫ i, deriv (J i) 0 ∂μ) = 0)
    (hB : (∫ i, deriv (B i) 0 ∂μ) = pair) :
    -(16*π^2*deriv F 0) = 8/15*(1-log 2) + (16*π^2*F 0)/(248+2) := by
  rw [hd,h0]
  simp_rw [fun i => rooted_deriv (R i) (hl i) (hb i) (hj i)]
  have hh := integral_add (hiB.sub (hi.div_const 250))
        ((hiJ'.const_mul 8).add (hiJ.const_mul (8/500)))
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [hh,
      integral_sub hiB (hi.div_const 250), integral_add (hiJ'.const_mul 8) (hiJ.const_mul (8/500)),
      integral_div, integral_const_mul,integral_const_mul,hJ,hJ',hB,pair_value]
  ring

end UV.EditionHard
