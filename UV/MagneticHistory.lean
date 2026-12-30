import UV.MagneticCharacteristic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Independent area draws, each with its own uniform duration.
The same resulting sum is fed to the two charged blocks. -/
noncomputable section
open Set MeasureTheory
namespace UV.MagneticReturn

def phase (x a : ℝ) := Complex.exp ((x*a:ℝ)*Complex.I)
def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)

theorem phase_product (x y a : ℝ) :
    phase x a * phase y a = phase (x+y) a := by
  simp only [phase,←Complex.exp_add,add_mul,Complex.ofReal_add]

theorem phase_sum (x a b : ℝ) :
    phase x (a+b) = phase x a * phase x b := by
  simp only [phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

instance : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw]

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]

theorem phase_int {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (x : ℝ) : Integrable (fun ω => phase x (X ω)) μ := by
  refine (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) ?_
  exact .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le

theorem one_history {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ × Ω → ℝ} (hX : Measurable X)
    (h : ∀ x, ∀ᵐ t ∂unitLaw, (∫ ω, phase x (X (t,ω)) ∂μ) = (f (t*x):ℂ)) (x : ℝ) :
    (∫ p, phase x (X p) ∂unitLaw.prod μ) = (F x:ℂ) := by
  rw [integral_prod _ (phase_int hX x),F,avg,←integral_complex_ofReal]
  exact integral_congr_ae (h x)

theorem two_histories {μ : Measure Ω} {ν : Measure Λ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X : ℝ × Ω → ℝ} {Y : ℝ × Λ → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (a : ∀ x, ∀ᵐ t ∂unitLaw, (∫ ω, phase x (X (t,ω)) ∂μ) = (f (t*x):ℂ))
    (b : ∀ x, ∀ᵐ t ∂unitLaw, (∫ ω, phase x (Y (t,ω)) ∂ν) = (f (t*x):ℂ)) (x : ℝ) :
    (∫ p, phase x (X p.1 + Y p.2) ∂(unitLaw.prod μ).prod (unitLaw.prod ν)) = (χ x:ℂ) := by
  simp_rw [phase_sum]
  rw [integral_prod_mul (fun p => phase x (X p)) (fun p => phase x (Y p)),
    one_history hX a,one_history hY b,χ,Complex.ofReal_pow,pow_two]

end UV.MagneticReturn
