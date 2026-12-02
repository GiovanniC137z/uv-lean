import UV.GaussianExactDiscontinuity

/-! The actual reflected, subtracted unit-vertex reference parameter
integral and its boundary spectrum, with all Feynman weights retained. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

def qedReferenceScalar (e m : ℝ) (z : ℂ) : ℂ :=
  (e^2/(2*Real.pi^2) : ℝ) * ∫ x in Icc (0 : ℝ) 1,
    (bubbleFeynmanWeight x : ℂ)*standardBubbleLog m z x

def qedReferenceUpperBoundary (e m s : ℝ) : ℂ :=
  (e^2/(2*Real.pi^2) : ℝ) * ∫ x in Icc (0 : ℝ) 1,
    (bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x

theorem weighted_standard_upper_log_integrable (m s : ℝ) :
    IntegrableOn (fun x => (bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x)
      (Icc (0 : ℝ) 1) := by
  apply (standard_bubble_upper_log_integrable m s).norm.mono'
    (by apply Measurable.aestronglyMeasurable
        exact (by unfold bubbleFeynmanWeight; fun_prop : Measurable (fun x : ℝ => (bubbleFeynmanWeight x : ℂ))).mul
          (standard_bubble_upper_log_measurable m s))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bubbleFeynmanWeight_bounds hx).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(bubbleFeynmanWeight_bounds hx).2])

theorem qed_reference_upper_boundary_tendsto {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (e : ℝ) :
    Tendsto (fun ε : ℝ => qedReferenceScalar e m ((s : ℂ)+(ε : ℂ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (qedReferenceUpperBoundary e m s)) := by
  let M : ℝ → ℝ := fun x => |Real.log (m^2)| +
    |Real.log (standardBubbleRealDenominator m s x)| + |Real.log (m^2+s+1)| + Real.pi
  have hMi : IntegrableOn M (Icc (0 : ℝ) 1) :=
    (((integrable_const |Real.log (m^2)|).add (standard_bubble_denominator_log_integrable m s)).add
      (integrable_const |Real.log (m^2+s+1)|)).add (integrable_const Real.pi)
  have hI : Tendsto (fun ε : ℝ => ∫ x in Icc (0 : ℝ) 1,
      (bubbleFeynmanWeight x : ℂ)*standardBubbleLog m ((s : ℂ)+(ε : ℂ)*I) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Icc (0 : ℝ) 1,
        (bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x)) := by
    apply tendsto_integral_filter_of_dominated_convergence M
    · exact Eventually.of_forall fun ε => by
        apply Measurable.aestronglyMeasurable
        unfold standardBubbleLog bubbleFeynmanWeight
        fun_prop
    · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (standard_bubble_real_denominator_nonzero_ae hm s)] with x hx hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bubbleFeynmanWeight_bounds hx).1]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by linarith [(bubbleFeynmanWeight_bounds hx).2])).trans
          (standard_bubble_log_upper_common_bound hs hε hx hn)
    · exact hMi
    · filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (standard_bubble_real_denominator_nonzero_ae hm s)] with x hx hn
      exact tendsto_const_nhds.mul (standard_bubble_upper_log_tendsto hx hn)
  exact tendsto_const_nhds.mul hI

theorem bubbleFeynmanWeight_interval_integral (a b : ℝ) :
    (∫ x in a..b, bubbleFeynmanWeight x) = (b^2/2-b^3/3)-(a^2/2-a^3/3) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => x^2/2-x^3/3)
  · intro x _
    convert (((hasDerivAt_id x).pow 2).div_const 2).sub
      (((hasDerivAt_id x).pow 3).div_const 3) using 1
    simp only [bubbleFeynmanWeight, id_eq]
    ring
  · exact (by unfold bubbleFeynmanWeight; fun_prop : Continuous bubbleFeynmanWeight).intervalIntegrable _ _

theorem qed_reference_cut_weight_integral {m s : ℝ} (hm : 0 < m) (hs : 4*m^2 < s) :
    (∫ x in Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s),
      bubbleFeynmanWeight x) = standardBoundaryBeta m s*(1+2*m^2/s)/6 := by
  obtain ⟨hb, _, hbsq⟩ := standard_boundary_beta_bounds hm hs
  have hs0 : s ≠ 0 := ne_of_gt (lt_trans (by positivity) hs)
  have hle : standardBoundaryRootMinus m s ≤ standardBoundaryRootPlus m s := by
    unfold standardBoundaryRootMinus standardBoundaryRootPlus
    linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    bubbleFeynmanWeight_interval_integral]
  unfold standardBoundaryRootMinus standardBoundaryRootPlus
  apply (eq_div_iff (by norm_num : (6 : ℝ) ≠ 0)).mpr
  field_simp [hs0]
  nlinarith [congrArg (fun x : ℝ => x*standardBoundaryBeta m s) hbsq]

theorem qed_reference_upper_spectrum {m s : ℝ} (hm : 0 < m) (hs : 4*m^2 < s) (e : ℝ) :
    (qedReferenceUpperBoundary e m s).im =
      e^2/(12*Real.pi)*(1+2*m^2/s)*standardBoundaryBeta m s := by
  have hsub : Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s) ⊆ Icc (0 : ℝ) 1 := by
    obtain ⟨hlo,hhi⟩ := standard_boundary_roots_mem hm hs
    intro x hx
    exact ⟨hlo.1.trans hx.1.le,hx.2.le.trans hhi.2⟩
  have him (x : ℝ) : ((bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x).im =
      (Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s)).indicator
        (fun x : ℝ => Real.pi*bubbleFeynmanWeight x) x := by
    unfold standardBubbleUpperLog
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.add_im, zero_add, standard_boundary_negative_iff hm hs x]
    by_cases hx : x ∈ Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s)
    · simp [hx, mul_comm]
    · simp [hx]
  unfold qedReferenceUpperBoundary
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have himint : (∫ x in Icc (0 : ℝ) 1,
      (bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x).im =
      ∫ x in Icc (0 : ℝ) 1, ((bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x).im :=
    (integral_im (weighted_standard_upper_log_integrable m s)).symm
  rw [himint]
  simp_rw [him]
  rw [integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
    integral_const_mul, qed_reference_cut_weight_integral hm hs]
  field_simp
  ring

theorem qed_reference_below_threshold_im {m s : ℝ} (hs : 0 ≤ s) (hcut : s ≤ 4*m^2) (e : ℝ) :
    (qedReferenceUpperBoundary e m s).im = 0 := by
  unfold qedReferenceUpperBoundary
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have himint : (∫ x in Icc (0 : ℝ) 1,
      (bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x).im =
      ∫ x in Icc (0 : ℝ) 1, ((bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x).im :=
    (integral_im (weighted_standard_upper_log_integrable m s)).symm
  rw [himint]
  have he : (∫ x in Icc (0 : ℝ) 1,
      ((bubbleFeynmanWeight x : ℂ)*standardBubbleUpperLog m s x).im) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hd : 0 ≤ standardBubbleRealDenominator m s x := by
      have hw := bubbleFeynmanWeight_bounds hx
      dsimp only [standardBubbleRealDenominator]
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hw.2)]
    simp [standardBubbleUpperLog, not_lt.mpr hd]
  rw [he, mul_zero]

theorem qed_reference_spectrum_with_threshold {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (e : ℝ) :
    (qedReferenceUpperBoundary e m s).im =
      if 4*m^2 < s then e^2/(12*Real.pi)*(1+2*m^2/s)*Real.sqrt (1-4*m^2/s) else 0 := by
  by_cases h : 4*m^2 < s
  · rw [if_pos h]
    exact qed_reference_upper_spectrum hm h e
  · rw [if_neg h]
    exact qed_reference_below_threshold_im hs (le_of_not_gt h) e

end UV
