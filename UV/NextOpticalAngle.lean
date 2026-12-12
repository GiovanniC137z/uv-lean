import UV.RadialWardUniform

/-! Uniform angular remainders for the fixed-transfer Euclidean Ward test.
Working in inverse radius retains the unit direction throughout. -/

noncomputable section
namespace UV.SectorPlane.RadialWard.Compact
open MeasureTheory Filter Set Real
open scoped RealInnerProductSpace

private theorem axial_bound {P : DiracMomentum} (hP : P ≠ 0)
    (f : ℝ × ℝ → ℝ) (hf : ∀ z, 0 < out ‖P‖ z → ContDiffAt ℝ 1 f z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4*‖P‖ ≤ r → ∀ n : UnitVector DiracMomentum,
      |f (r⁻¹,⟪n.val,P⟫) - f (0,⟪n.val,P⟫)| ≤ C/r := by
  have hp := norm_pos_iff.mpr hP
  let K := Icc (0:ℝ) (4*‖P‖)⁻¹ ×ˢ Icc (-‖P‖) ‖P‖
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have hs : ∀ z ∈ K, ContDiffAt ℝ 1 f z := by
    rintro ⟨t,x⟩ ⟨⟨ht,ht'⟩,hx,_⟩
    have hb := mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 4*‖P‖)
    rw [inv_mul_cancel₀ (by positivity)] at hb
    apply hf
    unfold out
    dsimp at *
    nlinarith [mul_le_mul_of_nonneg_right hx ht, sq_nonneg (t*‖P‖)]
  have hd : ContinuousOn (fderiv ℝ f) K := fun z hz =>
    ((hs z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hd
  refine ⟨|C|,abs_nonneg _,fun r hr n => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hx : ⟪n.val,P⟫ ∈ Icc (-‖P‖) ‖P‖ := by
    simpa [n.property] using abs_le.mp (abs_real_inner_le_norm n.val P)
  have h₀ : (0,⟪n.val,P⟫) ∈ K := ⟨⟨le_rfl, by positivity⟩,hx⟩
  have ht : (r⁻¹,⟪n.val,P⟫) ∈ K :=
    ⟨⟨by positivity,inv_anti₀ (by positivity) hr⟩,hx⟩
  have h := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hs z hz).differentiableAt le_rfl)
    (fun z hz => (hC z hz).trans (le_abs_self _)) h₀ ht
  simpa [Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr0,div_eq_mul_inv,
    max_eq_left (inv_nonneg.mpr hr0.le)] using h

theorem uniform_radius {P : DiracMomentum} (hp : P ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4*‖P‖ ≤ r → ∀ n : UnitVector DiracMomentum,
      |‖r • n.val+P‖ - r - ⟪n.val,P⟫| ≤ C/r := by
  obtain ⟨C,hC,h⟩ := axial_bound hp _ (smooth_shift 0 ‖P‖)
  refine ⟨C,hC,fun r hr n => ?_⟩
  have hr0 : 0<r := lt_of_lt_of_le (by have := norm_pos_iff.mpr hp; positivity) hr
  have hz (x : ℝ) : shift 0 ‖P‖ (0,x) = x := by simp [shift,out]; ring
  specialize h r hr n
  rw [shift_ray _ hp hr0 n,hz] at h
  simpa [delta,energy,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq hr0.le,norm_smul,n.property,abs_of_pos hr0] using h

def deficit (m p : ℝ) (z : ℝ × ℝ) :=
  (p^2-shift m p z ^ 2)/(2*sqrt (1+(m*z.1)^2)*sqrt (out p z + (m*z.1)^2))

private theorem deficit_smooth (m p : ℝ) (z : ℝ × ℝ) (ho : 0<out p z) :
    ContDiffAt ℝ 1 (deficit m p) z := by
  have h : ContDiffAt ℝ 1 (out p) z := by unfold out; fun_prop
  have hs := smooth_shift m p z ho
  unfold deficit
  refine ContDiffAt.div (by fun_prop) (ContDiffAt.mul
    (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity)))
    (ContDiffAt.sqrt (by fun_prop) (by dsimp; positivity))) (by dsimp; positivity)

theorem deficit_ray {m r : ℝ} (hm : 0<m) {P : DiracMomentum} (hp : P ≠ 0)
    (hr : 0<r) (n : UnitVector DiracMomentum) :
    deficit m ‖P‖ (r⁻¹,⟪n.val,P⟫) =
      r^2*(1 - angle m (r • n.val) (r • n.val+P)) := by
  have e₁ : energy m (r • n.val) = r * sqrt (1+(m*r⁻¹)^2) := by
    rw [energy,momentumRoot_scale hr,transferScaledIncomingRoot,n.property,one_pow]
  have e₂ : energy m (r • n.val+P) =
      r * sqrt (‖n.val + r⁻¹ • P‖^2+(m*r⁻¹)^2) := by
    rw [energy,←scaled_shift_identity hr,momentumRoot_scale hr,transferScaledIncomingRoot]
  rw [deficit,angle_deficit hm,shift_ray _ hp hr n,out_ray,delta,e₁,e₂]
  dsimp only
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  field_simp

theorem uniform_deficit {m : ℝ} (hm : 0<m) {P : DiracMomentum} (hp : P ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4*‖P‖ ≤ r → ∀ n : UnitVector DiracMomentum,
      |1 - angle m (r • n.val) (r • n.val+P) -
        (‖P‖^2-⟪n.val,P⟫^2)/(2*r^2)| ≤ C/r^3 := by
  obtain ⟨C,hC,h⟩ := axial_bound hp _ (deficit_smooth m ‖P‖)
  refine ⟨C,hC,fun r hr n => ?_⟩
  have hr0 : 0<r := lt_of_lt_of_le (by have := norm_pos_iff.mpr hp; positivity) hr
  have hz (x : ℝ) : deficit m ‖P‖ (0,x) = (‖P‖^2-x^2)/2 := by
    have e : shift m ‖P‖ (0,x) = x := by simp [shift,out]; ring
    simp [deficit,e,out]
  specialize h r hr n
  rw [deficit_ray hm hp hr0 n,hz] at h
  rw [←mul_div_cancel_left₀ (1 - angle m (r • n.val) (r • n.val+P))
    (pow_ne_zero 2 hr0.ne'),div_mul_eq_div_div,←sub_div,abs_div,abs_of_pos (sq_pos_of_pos hr0),
    show r^3=r*r^2 by ring, div_mul_eq_div_div C r]
  exact div_le_div_of_nonneg_right h (sq_nonneg r)

/-- The uniform bound is valid for the original complex contraction, with
no discarded imaginary part. -/
theorem full_contact_remainder (a M e : ℝ) {m : ℝ} (hm : 0<m)
    {P : DiracMomentum} (hp : P ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 4*‖P‖ ≤ r → ∀ n : UnitVector DiracMomentum,
      ∀ G, DressedWardCompatible a M m G →
      ‖combined G a M m e P (r • n.val) -
        ((4*e^2*a*exp (-a*⟪n.val,P⟫)*(‖P‖^2-⟪n.val,P⟫^2)/r:ℝ):ℂ)‖ ≤ C/r^2 := by
  obtain ⟨C,hC,h⟩ := uniform_remainder a M e hm hp
  refine ⟨C,hC,fun r hr n G hw => ?_⟩
  have real (k : DiracMomentum) : combined G a M m e P k = ((combined G a M m e P k).re:ℂ) := by
    have h₁ := one_ratio a M hm P (k+P)
    rw [add_sub_cancel_right] at h₁
    rw [combined_identity hm hw,Matrix.trace_sub,h₁,one_ratio a M hm,
      ←Complex.ofReal_sub,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  rw [real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h r hr n G hw

end UV.SectorPlane.RadialWard.Compact
