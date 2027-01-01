import UV.VariationFinishHeat

/-! The field-dependent gauge orbit. The two densities need not commute.
The signs in the ordered conjugation determine the longitudinal contact. -/
noncomputable section
namespace UV.EditionOrbit
open MeasureTheory NormedSpace Set VariationFinish

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def orbit (X Y : E) (u : ℝ) := exp ℝ ((-u) • X) * Y * exp ℝ (u • X)

theorem derivative (X Y : E) (u : ℝ) :
    HasDerivAt (orbit X Y) (orbit X (Y*X-X*Y) u) u := by
  have h : HasDerivAt (fun z : ℝ => exp ℝ ((-z) • X)) (-(exp ℝ ((-u) • X)*X)) u := by
    simpa [Function.comp_def] using (hasDerivAt_exp_smul_const X (-u)).scomp u
      (hasDerivAt_id' u).neg
  convert (h.mul_const Y).mul (hasDerivAt_exp_smul_const' X u) using 1
  unfold orbit
  noncomm_ring

theorem continuous_orbit (X Y : E) : Continuous (orbit X Y) :=
  continuous_iff_continuousAt.mpr fun u => (derivative X Y u).continuousAt

theorem estimate (X Y : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 →
      ‖orbit X Y u - Y - u • (Y*X-X*Y)‖ ≤ C * |u|^2 := by
  let D := Y*X-X*Y
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (continuous_orbit X (D*X-X*D)).continuousOn
  have hp := (norm_nonneg _).trans (hC 0 (by constructor <;> norm_num))
  refine ⟨C, hp, fun u hu => ?_⟩
  have h (v : ℝ) (hv : v ∈ Icc (-|u|) |u|) : ‖orbit X D v - D‖ ≤ C * |u| := by
    have h1 := (abs_le.mpr hv).trans hu
    have a := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (derivative X D t).hasDerivWithinAt) hC
      (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num) (abs_le.mp h1)
    have b : orbit X D 0 = D := by simp [orbit,exp_zero]
    rw [b, sub_zero,Real.norm_eq_abs] at a
    exact a.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hv) hp)
  have hd (t) : HasDerivAt (fun z : ℝ => orbit X Y z - z • D) (orbit X D t - D) t := by
    simpa [D] using (derivative X Y t).sub ((hasDerivAt_id' t).smul_const D)
  have a := (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) h (abs_le.mp (show |(0:ℝ)| ≤ |u| by simp))
    (abs_le.mp le_rfl)
  rw [zero_smul,sub_zero,show orbit X Y 0 = Y by simp [orbit,exp_zero], sub_right_comm,
    sub_zero, Real.norm_eq_abs,mul_assoc,←sq] at a
  exact a

def contact (X Y : E) (e : ℝ) :=
  exp ℝ ((-e) • X) * deriv (fun t : ℝ => exp ℝ (e • (X + t • Y))) 0

theorem integral_contact (X Y : E) (e : ℝ) :
    contact X Y e = e • ∫ t in (0:ℝ)..1, orbit X Y (t*e) := by
  have hd : HasDerivAt (fun t : ℝ => (-e) • (X + t • Y)) ((-e) • Y) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add X).const_smul (-e)
  have a := (duhamel hd 1).deriv
  simp only [heat,neg_smul,one_smul,neg_neg,zero_smul,add_zero] at a
  unfold contact
  rw [a,insertion]
  have hc : Continuous (fun t : ℝ => heat (-(e • X)) (1-t) * (-(e • Y)) * heat (-(e • X)) t) :=
    (((heat_time _).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (heat_time _)
  let L := ContinuousLinearMap.mul ℝ E (exp ℝ ((-e) • X))
  rw [mul_neg, show ∀ z, exp ℝ ((-e) • X) * z = L z from fun _ => rfl,
    ← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _), ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  change -(exp ℝ ((-e) • X) * _) = _
  have ex (u : ℝ) : heat (-(e • X)) u = exp ℝ ((u*e) • X) := by
    simp [heat,smul_smul,neg_mul]
  simp only [ex,←mul_assoc,mul_neg,neg_mul,neg_neg,mul_smul_comm,smul_mul_assoc,orbit]
  rw [←exp_add_of_commute (((Commute.refl X).smul_left (-e)).smul_right ((1-t)*e)),
    ←add_smul,show -e+(1-t)*e = -(t*e) by ring]

theorem remainder (X Y : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, |e| ≤ 1 →
      ‖contact X Y e - e • Y - (e^2/2) • (Y*X-X*Y)‖ ≤ C * |e|^3 := by
  obtain ⟨C,hp,h⟩ := estimate X Y
  refine ⟨C, hp, fun e he => ?_⟩
  let D := Y*X-X*Y
  let f := fun t : ℝ => orbit X Y (t*e)
  have hf : Continuous f := (continuous_orbit X Y).comp (continuous_id.mul continuous_const)
  have b (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖f t - Y - (t*e) • D‖ ≤ C * |e|^2 := by
    rw [uIoc_of_le zero_le_one] at ht
    have hx : |t*e| ≤ |e| := by
      rw [abs_mul,abs_of_pos ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    exact (h _ (hx.trans he)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hx 2) hp)
  have a := intervalIntegral.norm_integral_le_of_norm_le_const b
  rw [intervalIntegral.integral_sub ((hf.sub continuous_const).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => (t*e) • D) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_mul_const, integral_id] at a
  norm_num at a
  have z := mul_le_mul_of_nonneg_left a (abs_nonneg e)
  rw [← Real.norm_eq_abs,← norm_smul,smul_sub,smul_sub,smul_smul] at z
  rw [integral_contact]
  rw [show e*(1/2*e) = e^2/2 by ring,Real.norm_eq_abs,←sq_abs e,
    show |e| * (C * |e|^2) = C * |e|^3 by ring, sq_abs] at z
  exact z

end UV.EditionOrbit
