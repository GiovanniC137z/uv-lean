import UV.TwoBodySpatialPhaseSpace
import UV.TwoBodyPhaseSpaceBounds

/-! Hilbert–Schmidt estimate in the reconstructed sector-plane. The axial
sum is the sum of the two positive shell magnitudes in natural units. -/

noncomputable section
namespace UV.EditionMoment
open Real Set MeasureTheory UV
open scoped ENNReal

private theorem radial_push (m b : ℝ) (H : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (4*m^2), ENNReal.ofReal (√(s+b^2)) * H s) =
      ∫⁻ w in {x : ℝ | 0 < x ∧ 4*m^2 < x^2-b^2},
        ENNReal.ofReal (2*w^2) * H (w^2-b^2) := by
  let S := {x : ℝ | 0 < x ∧ 4*m^2 < x^2-b^2}
  have ms : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_const
      (by fun_prop : Measurable (fun x : ℝ => x^2-b^2)))
  have deriv (w : ℝ) (_ : w ∈ S) :
      HasDerivWithinAt (fun x => x^2-b^2) (2*w) S w := by
    simpa using (((hasDerivAt_id w).pow 2).sub_const (b^2)).hasDerivWithinAt
  have inj : InjOn (fun x => x^2-b^2) S := by
    intro w hw y hy he
    exact (sq_eq_sq₀ hw.1.le hy.1.le).mp (sub_left_inj.mp he)
  have img : (fun x => x^2-b^2) '' S = Ioi (4*m^2) := by
    ext s
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw.2
    · intro hs
      have pos : 0 < s+b^2 := by linarith [mem_Ioi.mp hs,sq_nonneg m,sq_nonneg b]
      have eq : (√(s+b^2))^2-b^2 = s := by rw [sq_sqrt pos.le,add_sub_cancel_right]
      exact ⟨_,⟨sqrt_pos.mpr pos,by rw [eq];exact hs⟩,eq⟩
  rw [← img,lintegral_image_eq_lintegral_abs_deriv_mul ms deriv inj]
  apply setLIntegral_congr_fun ms
  intro w hw
  have hw' := hw.1
  dsimp only
  rw [sub_add_cancel,sqrt_sq hw'.le,abs_of_pos (mul_pos zero_lt_two hw'),←mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*w),mul_assoc,←sq]

/-- Arbitrary measurable nonnegative weight, with no integrability hypothesis
on either side. The exact Jacobian gives the universal constant π/4. -/
theorem pair_hs_bound {m : ℝ} (hm : 0<m) (P : TwoBodySpatialMomentum)
    {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ q : TwoBodySpatialMomentum, H (twoBodyTotalEnergy m P q ^ 2 - ‖P‖^2)) ≤
      ENNReal.ofReal (π / 4) * ∫⁻ s in Ioi (4*m^2), ENNReal.ofReal (√(s+‖P‖^2)) * H s := by
  let T := twoBodyTotalEnergy m P
  let w := twoBodySpatialWeight m P
  let F := fun x : ℝ => ENNReal.ofReal (x^2) * H (x^2 - ‖P‖^2)
  have hF : Measurable F := by unfold F; fun_prop
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_ne_zero_iff.mpr
    (by positivity : 0 < ((2 * π)^2)⁻¹)) ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ ∫⁻ x, F x ∂twoBodyEnergyMeasure m P := by
      rw [twoBodyEnergyMeasure_lintegral _ _ _ hF]
      apply mul_le_mul_of_nonneg_left _ (zero_le _)
      apply lintegral_mono
      intro q
      let a := twoBodyOneParticleEnergy m q
      let b := twoBodyOneParticleEnergy m (P-q)
      have ha : 0 < a := by unfold a twoBodyOneParticleEnergy; positivity
      have hb : 0 < b := by unfold b twoBodyOneParticleEnergy; positivity
      have hw : 1 ≤ w q * (T q)^2 := by
        change 1 ≤ 1/(4*a*b) * (a+b)^2
        rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (a-b)]
      have hw' : 0 ≤ w q := by change 0 ≤ 1/(4*a*b); positivity
      change H (T q^2-‖P‖^2) ≤ ENNReal.ofReal (w q) * (ENNReal.ofReal (T q^2) * H _)
      rw [←mul_assoc,←ENNReal.ofReal_mul hw']
      exact le_mul_of_one_le_left' (ENNReal.ofReal_one.ge.trans (ENNReal.ofReal_le_ofReal hw))
    _ ≤ _ := by
      let S := {x : ℝ | 0 < x ∧ 4*m^2 < x^2-‖P‖^2}
      have ms : MeasurableSet S :=
        (measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_const
          (by fun_prop : Measurable (fun x : ℝ => x^2-‖P‖^2)))
      rw [twoBodyEnergyMeasure_density,lintegral_withDensity_eq_lintegral_mul volume
        (twoBodyPhaseDensity_measurable _ _).ennreal_ofReal hF,radial_push,
        ←lintegral_indicator ms,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      by_cases h : x ∈ S
      · simp only [Pi.mul_apply, F, indicator_of_mem h]
        rw [←mul_assoc,←mul_assoc,←mul_assoc,
          ←ENNReal.ofReal_mul (twoBodyPhaseDensity_bounds _ _ _).1,
          ←ENNReal.ofReal_mul (by positivity : 0 ≤ ((2*π)^2)⁻¹),
          ←ENNReal.ofReal_mul (by positivity : 0 ≤ ((2*π)^2)⁻¹ * (π / 4))]
        apply mul_le_mul_of_nonneg_right _ (zero_le _)
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right (twoBodyPhaseDensity_bounds _ _ _).2 (sq_nonneg x)).trans ?_
        exact le_of_eq (by field_simp;ring)
      · simp only [Pi.mul_apply, twoBodyPhaseDensity, if_neg (show ¬ (0<x ∧ 4*m^2 < x^2-‖P‖^2) from h),
          ENNReal.ofReal_zero,zero_mul,zero_le]

theorem pair_hs {m : ℝ} (hm : 0<m) (P : TwoBodySpatialMomentum)
    {h : ℝ → ℂ} (cont : Continuous h) :
    (∫⁻ q : TwoBodySpatialMomentum, ENNReal.ofReal (‖h (twoBodyTotalEnergy m P q ^ 2 - ‖P‖^2)‖^2)) ≤
      ENNReal.ofReal (π / 4) * ∫⁻ s in Ioi (4*m^2), ENNReal.ofReal (√(s+‖P‖^2) * ‖h s‖^2) := by
  simp_rw [ENNReal.ofReal_mul (sqrt_nonneg _)]
  exact pair_hs_bound hm P (H:=fun s => ENNReal.ofReal (‖h s‖^2)) (by fun_prop)

end UV.EditionMoment
