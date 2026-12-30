import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! The paired displacement integral and its spatial Gaussian transform.
The angular-frequency convention uses exp(i⟨x,k⟩), with all physical
Fourier constants outside the characteristic function. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace ComplexConjugate ENNReal

namespace UV.SewnOverlap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]

def phase (k x : Space d) := Complex.exp ((⟪x,k⟫:ℂ)*Complex.I)

theorem norm_phase (k x : Space d) : ‖phase k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem pair (k : Space d) :
    (↑(‖charFun μ k‖^2) : ℂ) =
      ∫ p, phase k (p.1-p.2) ∂μ.prod μ := by
  rw [Complex.sq_norm,← Complex.mul_conj,← charFun_neg,charFun_apply,charFun_apply,
    ← integral_prod_mul]
  congr 1
  funext p
  rw [phase,← Complex.exp_add,inner_sub_left,inner_neg_right]
  push_cast
  ring_nf

def heat (t : ℝ) (k : Space d) := exp (-t*‖k‖^2)

def overlap (μ : Measure (Space d)) (t : ℝ) :=
  ∫ p, exp (-(‖p.1-p.2‖^2)/(4*t)) ∂μ.prod μ

theorem heat_integrable {t : ℝ} (ht : 0 < t) : Integrable (heat (d:=d) t) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space d)
    (b := (t:ℂ)) (by simpa using ht) 0 0).norm
  unfold heat
  simpa [Complex.norm_exp,Complex.mul_re,← Complex.ofReal_pow] using h

theorem spatial {t : ℝ} (ht : 0 < t) (x : Space d) :
    (∫ k, (heat t k : ℂ) * phase k x) =
      (↑((π/t)^((d:ℝ)/2) * exp (-(‖x‖^2)/(4*t))) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b := (t:ℂ)) (by simpa using ht) Complex.I x
  have e (k : Space d) : (heat t k : ℂ) * phase k x =
      Complex.exp (-(t:ℂ)*‖k‖^2 + Complex.I*⟪x,k⟫) := by
    unfold heat phase
    rw [Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [h,Complex.I_sq,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_cpow (by positivity)]
  unfold Space
  rw [finrank_euclideanSpace_fin]
  push_cast
  ring_nf

theorem paired_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun k => heat t k * ‖charFun μ k‖^2) := by
  have hw := (heat_integrable (d:=d) ht).mul_const (μ.real univ ^ 2)
  unfold heat at hw ⊢
  refine hw.mono' (by fun_prop) (ae_of_all _ fun k => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le k) 2) (exp_pos _).le

/-- The exact paired formula at each positive time. Only this fixed-time
Fubini interchange needs a finite integral of the complex phase. -/
theorem paired_integral {t : ℝ} (ht : 0 < t) :
    (∫ k, heat t k * ‖charFun μ k‖^2) = (π/t)^((d:ℝ)/2) * overlap μ t := by
  let w := μ.prod μ
  let F := fun (k : Space d) (p : Space d × Space d) => (heat t k : ℂ) * phase k (p.1-p.2)
  have hF : Integrable (Function.uncurry F) (volume.prod w) := by
    refine ((heat_integrable (d:=d) ht).comp_fst (ν := w)).mono' ?_ (ae_of_all _ fun p => ?_)
    · unfold Function.uncurry F heat phase
      fun_prop
    · simp only [Function.uncurry,F,norm_mul,Complex.norm_real,norm_phase,mul_one]
      exact le_of_eq (Real.norm_of_nonneg (exp_pos _).le)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  calc
    _ = ∫ k, ∫ p, F k p ∂w := by
      congr 1
      funext k
      rw [Complex.ofReal_mul,pair,← integral_const_mul]
    _ = ∫ p, ∫ k, F k p ∂volume ∂w := integral_integral_swap hF
    _ = _ := by
      simp only [F,spatial ht,integral_complex_ofReal,overlap,integral_const_mul,w]

end UV.SewnOverlap
