import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! The elastic square as a form on a fixed constituent sector. Use the
underlying real Hilbert space of the complex space to take real parts.
The measure includes the polarization sum and the plane normalization. -/
noncomputable section
namespace UV.Elastic
open Real MeasureTheory
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def shifted (r e : ℝ) (a R : H) := a+(e/(r*√(2*r))) • R
def contact (r : ℝ) (R : H) := ‖R‖^2/(2*r^2)
def emission (r : ℝ) (a R : H) := 2*⟪a,R⟫/√(2*r)

theorem square_slot {r : ℝ} (hr : 0<r) (e : ℝ) (a R : H) :
    r*‖shifted r e a R‖^2 =
       r*‖a‖^2 + e*emission r a R + e^2*contact r R := by
  simp only [shifted,emission,contact,norm_add_sq_real,real_inner_smul_right,norm_smul,
    mul_pow,norm_eq_abs,sq_abs,div_pow,sq_sqrt (show 0≤2*r by positivity)]
  field_simp

/-- On any common form vector, finite Maxwell energy and the elastic
contact bound suffice for absolute integrability of the linear term.
Its sharp relative bound follows by varying the charge in the square. -/
theorem square_form {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : Ω→ℝ) (a R : Ω→H) (hr : ∀ᵐ k ∂μ, 0<r k)
    (hm : AEStronglyMeasurable (fun k => emission (r k) (a k) (R k)) μ)
    (ia : Integrable (fun k => r k * ‖a k‖^2) μ)
    (iR : Integrable (fun k => contact (r k) (R k)) μ) :
    let E := ∫ k, r k*‖a k‖^2 ∂μ
    let D := ∫ k, emission (r k) (a k) (R k) ∂μ
    let C := ∫ k, contact (r k) (R k) ∂μ
    Integrable (fun k => emission (r k) (a k) (R k)) μ ∧ D^2≤4*C*E ∧
    ∀ (e : ℝ) (ch V : ℝ), 0≤ch → 0≤V →
      let Href := ch + e^2*V + ∫ k,r k*‖shifted (r k) e (a k) (R k)‖^2 ∂μ
      Integrable (fun k => r k*‖shifted (r k) e (a k) (R k)‖^2) μ ∧
      0≤Href ∧ Href = ch + E + e*D + e^2*(V+C) := by
  intro E D C
  have lin : Integrable (fun k => emission (r k) (a k) (R k)) μ := by
    refine (ia.add iR).mono' hm ?_
    filter_upwards [hr] with k hk
    change ‖emission (r k) (a k) (R k)‖ ≤ r k * ‖a k‖^2 + contact (r k) (R k)
    have h (e : ℝ) := (square_slot hk e (a k) (R k)) ▸
      (mul_nonneg hk.le (sq_nonneg ‖shifted (r k) e (a k) (R k)‖))
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [h 1,h (-1)]
  have form (e : ℝ) :
      Integrable (fun k => r k*‖shifted (r k) e (a k) (R k)‖^2) μ ∧
      0≤(∫ k,r k*‖shifted (r k) e (a k) (R k)‖^2 ∂μ) ∧
      (∫ k,r k*‖shifted (r k) e (a k) (R k)‖^2 ∂μ)= E + e*D + e^2*C := by
    have eq : (fun k => r k*‖shifted (r k) e (a k) (R k)‖^2) =ᵐ[μ]
        (fun k => r k*‖a k‖^2 + e*emission (r k) (a k) (R k) + e^2*contact (r k) (R k)) :=
      hr.mono fun k hk => square_slot hk _ _ _
    refine ⟨((ia.add (lin.const_mul e)).add (iR.const_mul (e^2))).congr eq.symm,
      integral_nonneg_of_ae (hr.mono fun k hk => mul_nonneg hk.le (sq_nonneg _)),?_⟩
    have il : Integrable (fun k => r k*‖a k‖^2 + e*emission (r k) (a k) (R k)) μ := ia.add (lin.const_mul e)
    rw [integral_congr_ae eq,integral_add il (iR.const_mul (e^2)),
      integral_add ia (lin.const_mul e),integral_const_mul,integral_const_mul]
  have nonnegative (e : ℝ) : 0≤ C*(e*e)+D*e+E := by
    obtain ⟨_,h,h'⟩ := form e
    linarith
  have bound := discrim_le_zero nonnegative
  unfold discrim at bound
  refine ⟨lin,by linarith,?_⟩
  intro e ch V hc hv Href
  obtain ⟨i,h,h'⟩ := form e
  exact ⟨i,add_nonneg (by positivity) h,by unfold Href;rw [h'];ring⟩

end UV.Elastic
