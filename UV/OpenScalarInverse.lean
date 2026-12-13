import UV.MassTowerGap
import Mathlib.Tactic

noncomputable section
namespace UV.OpenScalarInverse
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Constant-source inverse in the velocity representation. The expectation
is the inner product against the constant unit vector of the probability law. -/
theorem projected_inverse {v : Ω → ℝ} (hv : Measurable v)
    {m l X : ℝ} (hm : 0<m) (hl : 0≤l) (hx : 0≤X) :
    let M := m+l
    let a := ∫ y, M/(M^2+X*(v y)^2) ∂ν
    let equation := fun u : Lp ℝ 2 ν =>
      ∀ᵐ y ∂ν, (M+X*(v y)^2/M)*u y - l*(∫ t, u t ∂ν) = 1
    0 < 1-l*a ∧ ∃ u, equation u ∧ (∫ t, u t ∂ν) = a/(1-l*a) ∧
      ∀ w, equation w → w = u := by
  intro M a equation
  have hp : 0<M := add_pos_of_pos_of_nonneg hm hl
  let f := fun y => M/(M^2+X*(v y)^2)
  have bound (y) : ‖f y‖ ≤ 1/M := by
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith [mul_nonneg hx (sq_nonneg (v y))]
  have hf : MemLp f 2 ν := MemLp.of_bound ((show Measurable f by unfold f; fun_prop).aestronglyMeasurable) (1/M) (ae_of_all _ bound)
  have ha : a ≤ 1/M := by
    have h := integral_mono (hf.integrable (by norm_num)) (integrable_const (1/M))
      (fun y => (le_abs_self (f y)).trans (by simpa [Real.norm_eq_abs] using bound y))
    simpa [a,f] using h
  have hd : 0 < 1-l*a := by
    have h : l * (1/M) < 1 := by
      rw [←mul_div_assoc,mul_one,div_lt_one hp]
      unfold M
      linarith
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_left ha hl).trans_lt h)
  have hf' := hf.const_mul (1-l*a)⁻¹
  let u := hf'.toLp _
  have hu : (fun y => u y) =ᵐ[ν] fun y => (1-l*a)⁻¹ * f y := hf'.coeFn_toLp
  have avg : (∫ t, u t ∂ν) = a/(1-l*a) := by
    rw [integral_congr_ae hu,integral_const_mul,div_eq_inv_mul]
  refine ⟨hd,u,?_,avg,?_⟩
  · filter_upwards [hu] with y hy
    rw [hy,avg]
    unfold f
    field_simp
  · intro w hw
    let b := ∫ t, w t ∂ν
    have eq : (fun t => w t) =ᵐ[ν] fun t => (1+l*b)*f t := by
      filter_upwards [hw] with y hy
      change (M+X*(v y)^2/M)*w y - l*b = 1 at hy
      unfold f
      field_simp at hy ⊢
      linear_combination hy
    have id : b = (1+l*b)*a := by
      exact (integral_congr_ae eq).trans (integral_const_mul _ _)
    have eb : b = a/(1-l*a) := by
      apply (eq_div_iff hd.ne').mpr
      linear_combination id
    apply Lp.ext
    filter_upwards [eq,hu] with y hy hy'
    rw [hy,hy',eb]
    field_simp
    ring

end UV.OpenScalarInverse
