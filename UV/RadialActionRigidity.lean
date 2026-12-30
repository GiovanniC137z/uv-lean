import UV.RadialActionMinimum

/-! At equality r⁴ f′ − 4 r³ f has a.e. vanishing derivative on
every closed interval away from the excluded tip. Hence f/r⁴ is
constant. This avoids assuming classical second derivatives. -/
noncomputable section
open MeasureTheory Set Real
namespace UV.WeightedRadialCurvatureSource
open AbsoluteContinuity WeightedRadialCurvature

def invariant (f g : ℝ → ℝ) (r : ℝ) := r^4*g r - 4*r^3*f r

theorem invariant_deriv {r : ℝ} {f g : ℝ → ℝ}
    (hf : HasDerivAt f (g r) r) (hg : HasDerivAt g (deriv g r) r)
    (he : deriv g r = 12*f r/r^2) :
    HasDerivAt (invariant f g) 0 r := by
  have hp (n : ℕ) : HasDerivAt (fun r : ℝ => r^n) ((n:ℝ)*r^(n-1)) r := by
    simpa using (hasDerivAt_id' r).pow n
  apply (((hp 4).fun_mul hg).fun_sub (((hp 3).const_mul 4).fun_mul hf)).congr_deriv
  rw [he]
  norm_num
  field_simp
  ring

variable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g)
include D

theorem invariant_zero (hs : g 1=4) (hE : curvatureAction f (deriv g) 1 = 144)
    {a : ℝ} (ha : 0<a) (hb : a≤1) : invariant f g a = 0 := by
  obtain ⟨hf,hg⟩ := segment_ac D ha hb
  have ac : AbsolutelyContinuousOnInterval (invariant f g) a 1 :=
    ((power_ac a 1 4).fun_mul hg).fun_sub (((power_ac a 1 3).const_mul 4).fun_mul hf)
  have hz : ∀ᵐ r ∂volume.restrict (uIcc a 1), HasDerivAt (invariant f g) 0 r := by
    have he := equation_at_minimum D hs hE ha hb
    rw [←uIcc_of_le hb] at he
    filter_upwards [segment_deriv D ha hb,he] with r hr eq
    exact invariant_deriv hr.2.2.1 hr.2.2.2 eq
  rw [←endpoints_equal_of_ae_deriv_zero ac hz]
  simp [invariant,D.profile_one,hs]

theorem quartic_unique (hs : g 1=4) (hE : curvatureAction f (deriv g) 1 = 144) :
    EqOn f (fun r => r^4) (Icc 0 1) ∧ EqOn g (fun r => 4*r^3) (Icc 0 1) := by
  have he : ∀ r ∈ Ioc (0:ℝ) 1, f r=r^4 := by
    intro a ha
    let F := fun r => f r*(r^4)⁻¹
    have hf := (segment_ac D ha.1 ha.2).1
    have ac : AbsolutelyContinuousOnInterval F a 1 := hf.fun_mul (reciprocal_ac ha.1 ha.2 4)
    have hz : ∀ᵐ r ∂volume.restrict (uIcc a 1), HasDerivAt F 0 r := by
      have hm := segment_deriv D ha.1 ha.2
      rw [uIcc_of_le ha.2] at hm ⊢
      filter_upwards [hm,ae_restrict_mem measurableSet_Icc] with r hr hx
      have h := invariant_zero D hs hE hr.1 hx.2
      have hp := hr.1
      rw [invariant] at h
      apply (hr.2.2.1.fun_mul (inv_derivative 4 hp)).congr_deriv
      norm_num
      field_simp
      apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne')
      linarith only [h]
    have h := endpoints_equal_of_ae_deriv_zero ac hz
    simp only [F,D.profile_one,one_pow,one_div,inv_one,←div_eq_mul_inv] at h
    exact (div_eq_iff (pow_ne_zero _ ha.1.ne')).mp h.symm |>.trans (one_mul _)
  constructor
  · intro a ha
    rcases ha.1.eq_or_lt with h|h
    · subst a;simp [D.profile_zero]
    exact he a ⟨h,ha.2⟩
  intro a ha
  rcases ha.1.eq_or_lt with h|h
  · subst a;simp [D.slope_zero]
  have hb := invariant_zero D hs hE h ha.2
  rw [invariant,he a ⟨h,ha.2⟩] at hb
  apply mul_left_cancel₀ (pow_ne_zero 4 h.ne')
  linarith only [hb]

end UV.WeightedRadialCurvatureSource
