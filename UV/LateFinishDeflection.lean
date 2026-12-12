import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The transfer coordinates here are ordered as ((Q₁,Q₀),(Q₂,Q₃)).
The stationary covariance is ρ and the positive relative rapidity is η. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real

abbrev BoostChart := (ℝ×ℝ)×(ℝ×ℝ)

def deflection (L η ρ : ℝ) (q : BoostChart) : ℝ :=
  let x := q.1.1
  let y := cosh η*q.1.1-sinh η*q.1.2
  let p := q.2.1^2+q.2.2^2
  exp (-L^2*((x^2+p)+(y^2+p)-2*ρ*(x*y+p))/2)

private def gauss (b t : ℝ) := exp (-b*t^2)

private theorem longitudinal {a b s : ℝ} (ha : 0<a) (hb : 0<b) (hs : 0<s) (v : ℝ) :
    (∫ z : ℝ×ℝ, gauss b z.1 * gauss a (v*z.1 + (-s)*z.2)) =
      (s⁻¹*√(π/a))*√(π/b) := by
  have e (x : ℝ) : (∫ y, gauss b x * gauss a (v*x + (-s)*y)) =
      (s⁻¹*√(π/a))*gauss b x := by
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => gauss a (v*x+y)) (-s),
      integral_add_left_eq_self,abs_inv,abs_neg,abs_of_pos hs,smul_eq_mul,mul_comm]
    exact congrArg (fun t => (s⁻¹*t)*gauss b x) (integral_gaussian a)
  have i : Integrable (fun z : ℝ×ℝ => gauss b z.1 * gauss a (v*z.1 + (-s)*z.2)) := by
    rw [Measure.volume_eq_prod]
    refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by unfold gauss; fun_prop))).mpr ⟨?_,?_⟩
    · exact ae_of_all _ fun x => ((integrable_comp_mul_left_iff (fun t => gauss a (v*x+t))
        (neg_ne_zero.mpr hs.ne')).mpr ((integrable_exp_neg_mul_sq ha).comp_add_left _)).const_mul (gauss b x)
    · have nn (x y : ℝ) : 0 ≤ gauss b x * gauss a (v*x + (-s)*y) :=
        mul_nonneg (exp_nonneg _) (exp_nonneg _)
      simp only [Real.norm_of_nonneg (nn _ _),e]
      exact (integrable_exp_neg_mul_sq hb).const_mul _
  rw [Measure.volume_eq_prod] at i ⊢
  rw [integral_prod _ i]
  simp only [e,integral_const_mul]
  exact congrArg (fun t => (s⁻¹*√(π/a))*t) (integral_gaussian b)

theorem deflection_rank {L η ρ : ℝ} (hL : 0<L) (hη : 0<η) (hρ : |ρ|<1) :
    Integrable (fun q => |deflection L η ρ q|^2) ∧
    (∫ q, |deflection L η ρ q|^2) =
      π^2/(2*L^4*sinh η*(1-ρ)*√(1-ρ^2)) := by
  have hs := sinh_pos_iff.mpr hη
  have h₁ : 0<1-ρ := by linarith [(le_abs_self ρ)]
  have h₂ : 0<1-ρ^2 := by nlinarith [sq_abs ρ,abs_nonneg ρ]
  let c := 2*L^2*(1-ρ)
  have hc : 0<c := by unfold c; positivity
  let F := fun z : ℝ×ℝ => gauss (L^2*(1-ρ^2)) z.1 *
    gauss (L^2) ((cosh η-ρ)*z.1+(-sinh η)*z.2)
  have fact (q : BoostChart) :
      |deflection L η ρ q|^2 = F q.1*(gauss c q.2.1 * gauss c q.2.2) := by
    simp only [deflection,F,gauss,c,abs_of_pos (exp_pos _)]
    rw [sq,←exp_add,←exp_add,←exp_add,←exp_add]
    congr 1
    ring
  have val : (∫ q, |deflection L η ρ q|^2) =
      π^2/(2*L^4*sinh η*(1-ρ)*√(1-ρ^2)) := by
    simp_rw [fact]
    rw [Measure.volume_eq_prod,integral_prod_mul F (fun z : ℝ×ℝ => gauss c z.1 * gauss c z.2),
      Measure.volume_eq_prod,integral_prod_mul (gauss c) (gauss c)]
    have t : (∫ x,gauss c x)=√(π/c) := integral_gaussian c
    rw [t,Real.mul_self_sqrt (by positivity)]
    unfold F
    rw [←Measure.volume_eq_prod,longitudinal (sq_pos_of_pos hL) (mul_pos (sq_pos_of_pos hL) h₂) hs,
      Real.sqrt_div pi_pos.le, Real.sqrt_div pi_pos.le,Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq hL.le]
    unfold c
    field_simp
    nlinarith [Real.sq_sqrt pi_pos.le]
  refine ⟨?_,val⟩
  by_contra hn
  rw [integral_undef hn] at val
  exact (by positivity : 0 < π^2/(2*L^4*sinh η*(1-ρ)*√(1-ρ^2))).ne val

end UV.LateFinish
