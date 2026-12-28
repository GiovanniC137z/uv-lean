import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A weighted square inequality on the full time line. This form also applies to the signed difference of two oscillator responses. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
theorem discriminant {m a b : ℝ} (hm : 0≤m)
    (h : ∀ t : ℝ, 2*t*a ≤ t^2*m+b) : a^2≤m*b := by
  rcases hm.eq_or_lt with he|hp
  · subst m
    by_cases ha : a=0
    · simp [ha]
    have hx := h ((b+1)/(2*a))
    have eq : 2*((b+1)/(2*a))*a=b+1 := by field_simp
    linarith
  have hx := h (a/m)
  field_simp at hx
  nlinarith

theorem weighted {k f : X → ℝ} (hk : Integrable k μ)
    (hf : Integrable (fun x => |k x| *f x^2) μ) :
    (∫ x,k x*f x ∂μ)^2 ≤ (∫ x,|k x| ∂μ)*(∫ x,|k x| *f x^2 ∂μ) := by
  by_cases hv : Integrable (fun x => k x*f x) μ
  · apply discriminant (integral_nonneg fun x => abs_nonneg _)
    intro t
    rw [←integral_const_mul,←integral_const_mul,← integral_add (hk.abs.const_mul _) hf]
    apply integral_mono (hv.const_mul _) ((hk.abs.const_mul _).add hf)
    intro x
    simp only [Pi.add_apply]
    by_cases h : 0≤k x
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sq_nonneg (t-f x))]
    rw [abs_of_neg (not_le.mp h)]
    nlinarith [mul_nonneg (neg_nonneg.mpr (not_le.mp h).le) (sq_nonneg (t+f x))]
  rw [integral_undef hv]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  exact mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
    (integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))

def Budget (μ : Measure X) (f : X → ℝ) (a : ℝ) :=
  Integrable (fun x => f x^2) μ ∧ (∫ x,f x^2 ∂μ)≤a

theorem Budget.weaken {a b : ℝ} {f : X → ℝ} (h : Budget μ f a) (hab : a≤b) :
    Budget μ f b := ⟨h.1,h.2.trans hab⟩

theorem Budget.congr {a : ℝ} {f g : X → ℝ} (h : Budget μ f a)
    (e : ∀ x,f x=g x) : Budget μ g a := funext e ▸ h

theorem Budget.scale {a : ℝ} {f : X → ℝ} (h : Budget μ f a) (c : ℝ) :
    Budget μ (fun x => c*f x) (c^2*a) := by
  simp only [Budget,mul_pow,integral_const_mul]
  exact ⟨h.1.const_mul _,mul_le_mul_of_nonneg_left h.2 (sq_nonneg _)⟩

theorem Budget.add {a b : ℝ} {f g : X → ℝ} (h : Budget μ f a) (k : Budget μ g b)
    (hf : Measurable f) (hg : Measurable g) :
    Budget μ (fun x => f x+g x) (2*(a+b)) := by
  have hm (x) : ‖(f x+g x)^2‖≤2*(f x^2+g x^2) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x-g x)]
  have hi := (h.1.add'' k.1).const_mul 2
  have hs := hi.mono' (f:=fun x => (f x+g x)^2)
    ((hf.add hg).pow_const 2).aestronglyMeasurable (ae_of_all _ hm)
  refine ⟨hs,(integral_mono hs hi (fun x => (le_abs_self _).trans (hm x))).trans ?_⟩
  simp only [integral_const_mul,integral_add h.1 k.1]
  linarith [h.2,k.2]

end UV.SlabPhoton.Vacuum
