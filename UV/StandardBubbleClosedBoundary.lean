import UV.GaussianExactDiscontinuity

/-! The unnumbered explicit upper-rim logarithmic bubble formula in the proof
of the Gaussian growth corollary. The logarithms are actual integrals. -/
noncomputable section
open MeasureTheory Set

namespace UV

theorem standard_boundary_denominator_log_integral {m s : ℝ}
    (hm : 0 < m) (hs : 4*m^2 < s) :
    (∫ x in Icc (0 : ℝ) 1, Real.log (standardBubbleRealDenominator m s x)) =
      Real.log s +
        ((1-standardBoundaryRootMinus m s)*Real.log (1-standardBoundaryRootMinus m s) +
          standardBoundaryRootMinus m s*Real.log (standardBoundaryRootMinus m s)-1) +
        ((1-standardBoundaryRootPlus m s)*Real.log (1-standardBoundaryRootPlus m s) +
          standardBoundaryRootPlus m s*Real.log (standardBoundaryRootPlus m s)-1) := by
  rw [integral_congr_ae (standard_boundary_log_factorization_ae hm hs),
    integral_add (f := fun x : ℝ => Real.log s+Real.log (x-standardBoundaryRootMinus m s))
      (g := fun x : ℝ => Real.log (x-standardBoundaryRootPlus m s))
      ((integrable_const _).add (translated_log_integrable _))
      (translated_log_integrable _),
    integral_add (f := fun _x : ℝ => Real.log s)
      (g := fun x : ℝ => Real.log (x-standardBoundaryRootMinus m s))
      (integrable_const _) (translated_log_integrable _),
    translated_log_integral, translated_log_integral]
  simp

theorem standard_boundary_log_closed_value {m s : ℝ}
    (hm : 0 < m) (hs : 4*m^2 < s) :
    Real.log (m^2) -
      (∫ x in Icc (0 : ℝ) 1, Real.log (standardBubbleRealDenominator m s x)) =
      2-standardBoundaryBeta m s*
        Real.log ((1+standardBoundaryBeta m s)/(1-standardBoundaryBeta m s)) := by
  obtain ⟨hb0,hb1,hb⟩ := standard_boundary_beta_bounds hm hs
  have hs0 : 0<s := lt_of_le_of_lt (by positivity) hs
  have hb1s : standardBoundaryBeta m s < 1 := by
    by_contra h
    have he : standardBoundaryBeta m s=1 := le_antisymm hb1 (le_of_not_gt h)
    rw [he] at hb
    nlinarith [sq_pos_of_pos hm]
  have ha : 0<standardBoundaryRootMinus m s := by
    unfold standardBoundaryRootMinus
    linarith
  have hc : 0<standardBoundaryRootPlus m s := by
    unfold standardBoundaryRootPlus
    positivity
  have hca : 1-standardBoundaryRootMinus m s=standardBoundaryRootPlus m s := by
    unfold standardBoundaryRootMinus standardBoundaryRootPlus
    ring
  have hac : 1-standardBoundaryRootPlus m s=standardBoundaryRootMinus m s := by
    unfold standardBoundaryRootMinus standardBoundaryRootPlus
    ring
  have hprod : m^2=s*standardBoundaryRootMinus m s*standardBoundaryRootPlus m s := by
    have h := standard_boundary_denominator_factor hm hs 0
    simpa [standardBubbleRealDenominator,bubbleFeynmanWeight] using h
  have hlog : Real.log (m^2)=Real.log s+
      Real.log (standardBoundaryRootMinus m s)+Real.log (standardBoundaryRootPlus m s) := by
    rw [hprod, Real.log_mul (mul_ne_zero hs0.ne' ha.ne') hc.ne',
      Real.log_mul hs0.ne' ha.ne']
  have hratio : (1+standardBoundaryBeta m s)/(1-standardBoundaryBeta m s)=
      standardBoundaryRootPlus m s/standardBoundaryRootMinus m s := by
    unfold standardBoundaryRootPlus standardBoundaryRootMinus
    field_simp [(sub_pos.mpr hb1s).ne']
  rw [standard_boundary_denominator_log_integral hm hs,hca,hac,hlog,hratio,
    Real.log_div hc.ne' ha.ne']
  unfold standardBoundaryRootMinus standardBoundaryRootPlus
  ring

theorem standard_bubble_upper_boundary_closed_real {m s : ℝ}
    (hm : 0<m) (hs : 4*m^2<s) :
    (16*Real.pi^2)*(standardBubbleUpperBoundary m s).re =
      2-standardBoundaryBeta m s*
        Real.log ((1+standardBoundaryBeta m s)/(1-standardBoundaryBeta m s)) := by
  have hI := standard_bubble_upper_log_integrable m s
  have hLI : IntegrableOn (fun x : ℝ =>
      Real.log (standardBubbleRealDenominator m s x)) (Icc (0 : ℝ) 1) := by
    refine (standard_bubble_denominator_log_integrable m s).mono' ?_ ?_
    · unfold standardBubbleRealDenominator bubbleFeynmanWeight
      exact (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => by simp)
  have hr : (∫ x in Icc (0 : ℝ) 1, standardBubbleUpperLog m s x).re =
      Real.log (m^2) -
        ∫ x in Icc (0 : ℝ) 1, Real.log (standardBubbleRealDenominator m s x) := by
    have hri := (integral_re hI).symm
    change (∫ x in Icc (0 : ℝ) 1, standardBubbleUpperLog m s x).re =
      ∫ x in Icc (0 : ℝ) 1, (standardBubbleUpperLog m s x).re at hri
    rw [hri]
    have hpoint (x : ℝ) : (standardBubbleUpperLog m s x).re =
        Real.log (m^2)-Real.log (standardBubbleRealDenominator m s x) := by
      simp only [standardBubbleUpperLog,Complex.add_re,Complex.ofReal_re]
      split_ifs <;> simp
    simp_rw [hpoint]
    rw [integral_sub (integrable_const _) hLI]
    simp
  unfold standardBubbleUpperBoundary
  rw [← Complex.ofReal_inv,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hr]
  have hpi : (16*Real.pi^2 : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc,mul_inv_cancel₀ hpi,one_mul]
  exact standard_boundary_log_closed_value hm hs

theorem standard_bubble_upper_boundary_closed_form {m s : ℝ}
    (hm : 0<m) (hs : 4*m^2<s) :
    ((16*Real.pi^2 : ℝ) : ℂ)*standardBubbleUpperBoundary m s =
      ((2-standardBoundaryBeta m s*
        Real.log ((1+standardBoundaryBeta m s)/(1-standardBoundaryBeta m s)) : ℝ) : ℂ) +
      Complex.I*(Real.pi*standardBoundaryBeta m s : ℝ) := by
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,add_zero,sub_zero]
    exact standard_bubble_upper_boundary_closed_real hm hs
  · simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,one_mul,add_zero]
    rw [standard_bubble_upper_boundary_im hm hs]
    field_simp

end UV
