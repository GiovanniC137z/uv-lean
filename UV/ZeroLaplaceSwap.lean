import UV.ContinueRelativeChargeRadial
import UV.ContinueRelativeChargeAverage
import Mathlib.Tactic

/-! Explicit Laplace pairs for the radial contact and separated
two-mark integrals. The signed interchange is justified for each
monomial on the full product of the two positive half-lines. -/

noncomputable section
open MeasureTheory Filter Set Real UV.SectorPlane UV.RelativeSoft
namespace UV.OutsideNormalization

abbrev positive := (volume : Measure ℝ).restrict (Ioi 0)

def Transfers (f g : ℝ → ℝ) : Prop :=
  Integrable f positive ∧ Integrable g positive ∧
    (∫ y, f y ∂positive) = ∫ t, g t ∂positive

variable {f g r s : ℝ → ℝ}

theorem transfer_add (h : Transfers f g) (k : Transfers r s) :
    Transfers (fun y => f y + r y) (fun t => g t + s t) := by
  refine ⟨h.1.add k.1, h.2.1.add k.2.1,?_⟩
  rw [integral_add h.1 k.1,integral_add h.2.1 k.2.1,h.2.2,k.2.2]

theorem transfer_sub (h : Transfers f g) (k : Transfers r s) :
    Transfers (fun y => f y - r y) (fun t => g t - s t) := by
  refine ⟨h.1.sub k.1, h.2.1.sub k.2.1,?_⟩
  rw [integral_sub h.1 k.1,integral_sub h.2.1 k.2.1,h.2.2,k.2.2]

theorem transfer_scale (a : ℝ) (h : Transfers f g) :
    Transfers (fun y => a * f y) (fun t => a * g t) := by
  refine ⟨h.1.const_mul a,h.2.1.const_mul a,?_⟩
  rw [integral_const_mul,integral_const_mul,h.2.2]

theorem transfer_congr (h : Transfers f g)
    (hf : ∀ y : ℝ, 0 < y → f y = r y) (hg : ∀ t : ℝ, 0 < t → g t = s t) :
    Transfers r s := by
  have hl : f =ᵐ[positive] r := (ae_restrict_mem measurableSet_Ioi).mono hf
  have hr : g =ᵐ[positive] s := (ae_restrict_mem measurableSet_Ioi).mono hg
  exact ⟨h.1.congr hl,h.2.1.congr hr,(integral_congr_ae hl.symm).trans
    (h.2.2.trans (integral_congr_ae hr))⟩

def leg (a b : ℝ) (n j : ℕ) (y : ℝ) :=
  expMonomial a n y * ((j.factorial:ℝ) / (b+y)^(j+1))

def coupled (a b : ℝ) (n j : ℕ) (y t : ℝ) :=
  expMonomial a n y * expMonomial b j t * exp (-(y*t))

theorem single_leg {b : ℝ} (hb : 0 < b) (a : ℝ) (n j : ℕ) (y : ℝ) (hy : 0 < y) :
    (∫ t, coupled a b n j y t ∂positive) = leg a b n j y := by
  have he (t : ℝ) : coupled a b n j y t = expMonomial a n y * expMonomial (b+y) j t := by
    simp only [coupled,expMonomial,add_mul,neg_add,exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul,exp_monomial_integral (add_pos hb hy)]
  rfl

theorem laplace_monomial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n j : ℕ) :
    Transfers (leg a b n j) (leg b a j n) := by
  have hi : Integrable (Function.uncurry (coupled a b n j)) (positive.prod positive) := by
    have hm : Continuous (Function.uncurry (coupled a b n j)) := by
      unfold coupled Function.uncurry expMonomial
      fun_prop
    have h₁ : Integrable (expMonomial a n) positive := exp_monomial_integrable ha n
    have h₂ : Integrable (expMonomial b j) positive := exp_monomial_integrable hb j
    have hh := h₁.mul_prod h₂
    refine hh.mono hm.aestronglyMeasurable ?_
    have hs : ∀ᵐ y ∂positive, 0 < y := ae_restrict_mem measurableSet_Ioi
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=positive) (ν:=positive)).ae hs,
      (Measure.quasiMeasurePreserving_snd (μ:=positive) (ν:=positive)).ae hs] with p h₁ h₂
    change 0 < p.1 at h₁
    change 0 < p.2 at h₂
    change ‖(expMonomial a n p.1 * expMonomial b j p.2) * exp (-(p.1*p.2))‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg h₁.le h₂.le)))
  refine transfer_congr (f:=fun y => ∫ t, coupled a b n j y t ∂positive)
    (g:=fun t => ∫ y, coupled a b n j y t ∂positive)
    ⟨hi.integral_prod_left,hi.integral_prod_right,integral_integral_swap hi⟩
    (single_leg hb a n j) ?_
  intro t ht
  rw [← single_leg ha b j n t ht]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp [coupled,mul_comm]

end UV.OutsideNormalization