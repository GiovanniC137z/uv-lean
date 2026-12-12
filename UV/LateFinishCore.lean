import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Isolated coefficient results from the fourth and fifth investigations. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace Topology

/-- Complete the square in the whole real Hilbert space, including unobserved
components. Complex Hilbert spaces can be regarded as real spaces here. -/
theorem boost_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r w : ℝ} (hr : 0<r) (hw : 0<w) (e : ℝ) (j x : E) :
    let cost := e^2/2 * (‖x‖^2 + ‖j-(w+r) • x‖^2/(r*(w+r)))
    let floor := e^2*‖j‖^2/(2*(w+r)*(w+2*r))
    floor ≤ cost ∧ (cost = floor ↔ e=0 ∨ x = (w+2*r)⁻¹ • j) := by
  intro cost floor
  have he : cost-floor = (e^2*(w+2*r)/(2*r)) * ‖x-(w+2*r)⁻¹ • j‖^2 := by
    simp only [cost,floor,norm_sub_sq_real,real_inner_smul_right,real_inner_comm j x,norm_smul,
      Real.norm_of_nonneg (by positivity : 0≤w+r), Real.norm_of_nonneg (by positivity : 0≤(w+2*r)⁻¹)]
    field_simp
    ring
  constructor
  · exact sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ (e^2*(w+2*r)/(2*r)) * ‖x-(w+2*r)⁻¹ • j‖^2))
  · rw [← sub_eq_zero,he]
    simp [mul_eq_zero,div_eq_zero_iff,show w+2*r≠0 by positivity,hr.ne',sub_eq_zero]

private theorem neg_three_halves (t : ℝ) (ht : 0<t) :
    t ^ (-(3/2:ℝ)) = (t*√t)⁻¹ := by
  rw [Real.rpow_neg ht.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add ht,Real.rpow_one,
    ←Real.sqrt_eq_rpow]

/-- Average the actual shape-one-half density against the given infinite
spectral intensity. This is a pointwise density identity for each T>0. -/
theorem excursion_levy {s₀ k T : ℝ} (hs : 0<s₀) (hk : 0<k) (ht : 0<T) (C : ℝ) :
    (∫ s in Ioi s₀, (s*(C*s^(-(3/2:ℝ)))/(4*k)) * (√s*exp (-(s*T/4))/(2*√(π*T)))) =
      C/(2*k*√π)*T^(-(3/2:ℝ))*exp (-(s₀*T/4)) := by
  calc
    _ = ∫ s in Ioi s₀, (C/(8*k*√(π*T))) * exp ((-(T/4))*s) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s h
      have hpos := hs.trans h
      dsimp only
      rw [neg_three_halves s hpos,show -(s*T/4)=-(T/4)*s by ring]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(T/4)<0),
        show -(T/4)*s₀ = -(s₀*T/4) by ring,neg_three_halves T ht,Real.sqrt_mul pi_pos.le]
      field_simp
      ring

def magneticQuotient (G : ℂ → ℂ) (D : ℝ) (z : ℂ) :=
  z*G z/(1-Complex.exp (-D*z))

def firstHarmonic (x D : ℝ) : ℂ := x+Complex.I*(2*π/D)

/-- The first-harmonic estimate from a positive Laplace representation of
the translated derivative. Only the two indicated Laplace values are needed. -/
theorem field_harmonic {x D : ℝ} (hx : 0<x) (hd : 0<D)
    (G : ℂ → ℂ) (μ : Measure ℝ)
    (h₀ : magneticQuotient G D x = ∫ s,Complex.exp (-(x:ℂ)*s) ∂μ)
    (h₁ : magneticQuotient G D (firstHarmonic x D) =
      ∫ s,Complex.exp (-firstHarmonic x D*s) ∂μ) :
    ‖G (firstHarmonic x D)‖ ≤ x*(G x).re / ‖firstHarmonic x D‖ := by
  let z := firstHarmonic x D
  have zr : z.re = x := by simp [z,firstHarmonic,Complex.mul_re]
  have nz : 0<‖z‖ := norm_pos_iff.mpr fun h => hx.ne' (by rw [←zr,h,Complex.zero_re])
  have b : ‖magneticQuotient G D z‖ ≤ (magneticQuotient G D x).re := by
    rw [h₀,show magneticQuotient G D z = _ from h₁]
    apply (norm_integral_le_integral_norm _).trans
    have he : (∫ s,Complex.exp (-(x:ℂ)*s) ∂μ) = ↑(∫ s,exp (-x*s) ∂μ) := by
      rw [← integral_complex_ofReal]
      simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    rw [he,Complex.ofReal_re]
    simp only [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,show (firstHarmonic x D).re=x from zr]
    exact le_rfl
  have eh : Complex.exp (-D*z) = (exp (-D*x):ℂ) := by
    rw [show -(D:ℂ)*z=↑(-D*x)+ -(2*π*Complex.I) by
      dsimp [z,firstHarmonic]
      push_cast
      have hn : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
      ring,Complex.exp_add,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one,Complex.ofReal_exp]
  have pos : 0 < 1-exp (-D*x) := sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  have e₀ : Complex.exp (-(D:ℂ)*x) = (exp (-D*x):ℂ) := by simp
  unfold magneticQuotient at b
  rw [eh,e₀,←Complex.ofReal_one,←Complex.ofReal_sub,norm_div,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg pos.le,Complex.div_ofReal_re,Complex.re_ofReal_mul] at b
  rw [le_div_iff₀ nz,mul_comm]
  exact (div_le_div_iff_of_pos_right pos).mp b

end UV.LateFinish
