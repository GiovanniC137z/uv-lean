import UV.ContinueWilsonVisitSource
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! A compact switching pulse in the connected curvature test. The inner
integral is moved from the ordered half-line to the positive lag, and a
uniform derivative bound controls the remainder before integrating in t. -/
noncomputable section
namespace UV.EditionSwitch
open MeasureTheory Set Real Filter
open scoped Topology

def lag (η : ℝ → ℝ) (b t : ℝ) :=
  ∫ u in Iio t, η t * η u * exp (-b * (t-u))

theorem change_lag (η : ℝ → ℝ) (b t : ℝ) :
    lag η b t = ∫ v in Ioi (0:ℝ), η t * η (t-v) * exp (-b*v) := by
  have H := (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).setIntegral_preimage_emb
    (Homeomorph.subLeft t).measurableEmbedding
    (fun u => η t * η u * exp (-b * (t-u))) (Iio t)
  have hp : (fun x : ℝ => t-x) ⁻¹' Iio t = Ioi (0:ℝ) := by
    ext x
    simp
  simpa only [lag, hp, sub_sub_cancel] using H.symm

variable {η : ℝ → ℝ} {b C : ℝ}

private theorem moments (hb : 0 < b) :
    IntegrableOn (fun v => exp (-b*v)) (Ioi (0:ℝ)) ∧
    (∫ v in Ioi (0:ℝ), exp (-b*v)) = 1/b ∧
    IntegrableOn (fun v => v*exp (-b*v)) (Ioi (0:ℝ)) ∧
    (∫ v in Ioi (0:ℝ), v*exp (-b*v)) = 1/b^2 := by
  have h₁ := integral_rpow_mul_exp_neg_mul_Ioi (a:=1) one_pos hb
  have h₂ := integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) hb
  refine ⟨integrableOn_exp_mul_Ioi (by linarith : -b < 0) 0, ?_, ?_, ?_⟩
  · simpa [neg_mul] using h₁
  · simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s:=1) (p:=1) (by norm_num) le_rfl hb
  · norm_num [Real.rpow_two,neg_mul] at h₂ ⊢
    simpa [one_div] using h₂

theorem lag_error (hd : Differentiable ℝ η) (hC : ∀ t, ‖deriv η t‖ ≤ C)
    (hb : 0 < b) (t : ℝ) :
    ‖lag η b t - η t ^ 2 / b‖ ≤ |η t| * C / b ^ 2 := by
  obtain ⟨ie,he,im,hm⟩ := moments hb
  let f := fun v => η t * η (t-v) * exp (-b*v)
  let g := fun v => η t ^ 2 * exp (-b*v)
  let w := fun v => (|η t| * C)*(v*exp (-b*v))
  have bound : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), ‖f v - g v‖ ≤ w v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f:=η)
      (fun x _ => hd x) (fun x _ => hC x) (mem_univ t) (mem_univ (t-v))
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, Real.norm_of_nonneg (mem_Ioi.mp hv).le] at h
    rw [show f v - g v = η t * (η (t-v)-η t)*exp (-b*v) by dsimp [f,g]; ring,
      norm_mul, norm_mul, Real.norm_eq_abs (η t), Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (abs_nonneg _))
      (exp_pos _).le).trans_eq (by unfold w; ring)
  have iw : IntegrableOn w (Ioi 0) := im.const_mul _
  have ig : IntegrableOn g (Ioi 0) := ie.const_mul _
  have hc := hd.continuous
  have isub : IntegrableOn (fun v => f v - g v) (Ioi 0) :=
    iw.mono' (by dsimp [f,g]; fun_prop) bound
  have iF : IntegrableOn f (Ioi 0) := by
    have ea : (fun v => f v - g v) + g = f := by ext v; exact sub_add_cancel _ _
    exact ea ▸ (isub.add ig)
  have e := norm_integral_le_of_norm_le iw bound
  rw [integral_sub iF ig] at e
  simp only [w,g,integral_const_mul,he,hm,mul_one_div] at e
  rw [change_lag]
  exact e

/-- A bound uniform in the positive spectral parameter. In particular
the implied constant of the b⁻² remainder depends only on the pulse. -/
theorem ordered_exchange (hd : ContDiff ℝ 1 η) (hs : HasCompactSupport η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 0 < b →
      Integrable (lag η b) ∧
      |(∫ t, lag η b t) - (∫ t, η t ^ 2) / b| ≤ K / b ^ 2 := by
  obtain ⟨C,hC⟩ := hs.deriv.exists_bound_of_continuous (hd.continuous_deriv le_rfl)
  have hC₀ := (norm_nonneg _).trans (hC 0)
  have hc := hd.continuous
  have hi : Integrable η := hc.integrable_of_hasCompactSupport hs
  refine ⟨(∫ t, |η t|)*C, mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hC₀, ?_⟩
  intro b hb
  have ms : AEStronglyMeasurable (lag η b) volume := by
    simp_rw [show lag η b = fun t => ∫ v in Ioi (0:ℝ), η t * η (t-v) * exp (-b*v)
      from funext (change_lag η b)]
    exact (show Continuous (fun p : ℝ × ℝ => η p.1 * η (p.1-p.2) * exp (-b*p.2)) by
      fun_prop).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have iw := (hi.abs.mul_const C).div_const (b^2)
  have ig : Integrable (fun t => η t ^ 2 / b) :=
    by
      simp_rw [pow_two]
      exact ((hc.mul hc).integrable_of_hasCompactSupport (hs.mul_right)).div_const _
  have eb := Eventually.of_forall (f:=ae (volume : Measure ℝ)) (lag_error (hd.differentiable le_rfl) hC hb)
  have ir : Integrable (fun t => lag η b t - η t ^ 2 / b) :=
    iw.mono' (ms.sub ig.aestronglyMeasurable) eb
  have il : Integrable (lag η b) := by
    convert ir.add ig using 1
    ext t
    simp
  refine ⟨il, ?_⟩
  have h := norm_integral_le_of_norm_le iw eb
  rw [integral_sub il ig,Real.norm_eq_abs,integral_div,integral_div,integral_mul_const] at h
  exact h

end UV.EditionSwitch
