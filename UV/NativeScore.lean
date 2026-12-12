import UV.WilsonSoftDeterminant
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! One normalized source, with bilinear connected covariances.
The interchange condition is stated before differentiating the quotient.
It is automatic on finite label spaces and holds under local domination. -/
noncomputable section
namespace UV.NativeScore
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Regular (μ : Measure Ω) (f : ℂ → Ω → ℂ) : Prop :=
  ∀ d : Ω → ℂ, Integrable d μ → (∀ x, HasDerivAt (fun z => f z x) (d x) 0) →
    HasDerivAt (fun z => ∫ x, f z x ∂μ) (∫ x, d x ∂μ) 0

theorem finite_regular [Fintype Ω] [MeasurableSingletonClass Ω] (f : ℂ → Ω → ℂ) :
    Regular μ f := by
  intro d hd h
  have he (z) := integral_fintype (f z) (μ:=μ) Integrable.of_finite
  simp_rw [he,integral_fintype d hd]
  exact HasDerivAt.fun_sum (fun x _ => (h x).const_smul (μ.real {x}))

omit [IsProbabilityMeasure μ] in
theorem dominated {f g : ℂ → Ω → ℂ} {b : Ω → ℝ} {ρ : ℝ} (hr : 0 < ρ)
    (hf : ∀ᶠ z in 𝓝 0, AEStronglyMeasurable (f z) μ) (hi : Integrable (f 0) μ)
    (hg : AEStronglyMeasurable (g 0) μ) (hb : Integrable b μ)
    (hd : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball (0:ℂ) ρ,
      HasDerivAt (fun s => f s x) (g z x) z ∧ ‖g z x‖ ≤ b x) :
    Regular μ f := by
  intro d _ h
  have he : d =ᵐ[μ] g 0 := hd.mono fun x hx => (h x).unique (hx _ (Metric.mem_ball_self hr)).1
  rw [integral_congr_ae he]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g) hr hf hi hg
    (hd.mono fun x hx z hz => (hx z hz).2) hb (hd.mono fun x hx z hz => (hx z hz).1)).2

def cov (μ : Measure Ω) (g u : Ω → ℂ) :=
  (∫ x, g x*u x ∂μ) - (∫ x, g x ∂μ)*(∫ x, u x ∂μ)
def weight (f : ℂ → Ω → ℂ) (z : ℂ) (x : Ω) := Complex.exp (-f z x)
def Z (μ : Measure Ω) (f : ℂ → Ω → ℂ) (z : ℂ) := ∫ x, weight f z x ∂μ
def avg (μ : Measure Ω) (f g : ℂ → Ω → ℂ) (z : ℂ) :=
  (∫ x, weight f z x*g z x ∂μ)/Z μ f z

variable {f g : ℂ → Ω → ℂ} {u v : Ω → ℂ}

theorem Z_zero (h0 : ∀ x, f 0 x = 0) : Z μ f 0 = 1 := by simp [Z,weight,h0]

omit [MeasurableSpace Ω] in
theorem weight_derivative (h0 : ∀ x, f 0 x = 0)
    (hf : ∀ x, HasDerivAt (fun z => f z x) (u x) 0) (x : Ω) :
    HasDerivAt (fun z => weight f z x) (-(u x)) 0 := by
  simpa [weight,h0,Pi.neg_def] using (hf x).neg.cexp

omit [IsProbabilityMeasure μ] in
theorem Z_derivative (h0 : ∀ x, f 0 x = 0) (hf : ∀ x, HasDerivAt (fun z => f z x) (u x) 0)
    (hu : Integrable u μ) (hw : Regular μ (weight f)) :
    HasDerivAt (Z μ f) (-(∫ x, u x ∂μ)) 0 := by
  rw [← integral_neg]
  exact hw _ hu.neg (weight_derivative h0 hf)

theorem score (h0 : ∀ x, f 0 x = 0) (hf : ∀ x, HasDerivAt (fun z => f z x) (u x) 0)
    (hg : ∀ x, HasDerivAt (fun z => g z x) (v x) 0) (_hG : Integrable (g 0) μ)
    (hu : Integrable u μ) (hv : Integrable v μ) (hc : Integrable (fun x => g 0 x*u x) μ)
    (hw : Regular μ (weight f)) (hn : Regular μ (fun z x => weight f z x*g z x)) :
    HasDerivAt (avg μ f g) ((∫ x, v x ∂μ) - cov μ (g 0) u) 0 := by
  have hs := hn (fun x => v x - g 0 x*u x) (hv.sub hc) (by
    intro x
    convert (weight_derivative h0 hf x).fun_mul (hg x) using 1
    simp only [weight,h0,neg_zero,Complex.exp_zero]
    ring)
  have he := Z_zero (μ:=μ) h0
  have h := hs.fun_div (Z_derivative h0 hf hu hw) (by rw [he]; simp)
  rw [integral_sub hv hc,he] at h
  convert h using 1
  simp only [weight,h0,neg_zero,Complex.exp_zero,one_mul,cov]
  ring

end UV.NativeScore
