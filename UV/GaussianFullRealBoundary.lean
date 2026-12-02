import UV.GaussianDirectedE1Boundary

/-! Completion of the directed Gaussian boundary formula on the entire real
axis, including spacelike invariants and the vanishing jump at threshold. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate
namespace UV

theorem standardBubbleRealDenominator_nonneg_subthreshold {m s x : ℝ}
    (hs : s ≤ 4 * m ^ 2) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ standardBubbleRealDenominator m s x := by
  obtain ⟨hw0, hw1⟩ := bubbleFeynmanWeight_bounds hx
  unfold standardBubbleRealDenominator
  by_cases hs0 : 0 ≤ s
  · nlinarith [mul_le_mul_of_nonneg_right hw1 hs0]
  · have h := mul_nonpos_of_nonneg_of_nonpos hw0 (le_of_not_ge hs0)
    nlinarith [sq_nonneg m]

theorem standardBubbleUpperBoundary_im_subthreshold {m s : ℝ} (hs : s ≤ 4 * m ^ 2) :
    (standardBubbleUpperBoundary m s).im = 0 := by
  unfold standardBubbleUpperBoundary
  rw [← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have himint : (∫ x in Icc (0 : ℝ) 1, standardBubbleUpperLog m s x).im =
      ∫ x in Icc (0 : ℝ) 1, (standardBubbleUpperLog m s x).im :=
    (integral_im (standard_bubble_upper_log_integrable m s)).symm
  rw [himint]
  have hzero : (∫ x in Icc (0 : ℝ) 1, (standardBubbleUpperLog m s x).im) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [standardBubbleUpperLog, if_neg (not_lt.mpr
      (standardBubbleRealDenominator_nonneg_subthreshold hs hx)), add_zero,
      Complex.ofReal_im, Pi.zero_apply]
  rw [hzero, mul_zero]

theorem gaussianBubbleUpperBoundary_im_subthreshold {m s : ℝ}
    (hs : s ≤ 4 * m ^ 2) (t : ℝ) : (gaussianBubbleUpperBoundary t m s).im = 0 := by
  unfold gaussianBubbleUpperBoundary gaussianNormalizedBubbleUpperBoundary
  rw [gaussian_remainder_real]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, standardBubbleUpperBoundary_im_subthreshold hs, mul_zero]

theorem standardBubbleUpperBoundary_eq_spacelike {m s : ℝ} (hm : 0 < m) (hs : s < 0) :
    standardBubbleUpperBoundary m s = standardBubble m (s : ℂ) := by
  unfold standardBubbleUpperBoundary standardBubble
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hd : 0 < standardBubbleRealDenominator m s x := by
    have h := mul_nonpos_of_nonneg_of_nonpos (bubbleFeynmanWeight_bounds hx).1 hs.le
    unfold standardBubbleRealDenominator
    nlinarith [sq_pos_of_pos hm]
  unfold standardBubbleUpperLog standardBubbleLog
  rw [if_neg (not_lt.mpr hd.le), add_zero,
    show ((m ^ 2 : ℝ) : ℂ) - (bubbleFeynmanWeight x : ℂ) * (s : ℂ) =
      (standardBubbleRealDenominator m s x : ℂ) by
        simp only [standardBubbleRealDenominator, Complex.ofReal_sub, Complex.ofReal_mul],
    ← Complex.ofReal_log (sq_nonneg m), ← Complex.ofReal_log hd.le,
    Complex.ofReal_sub]

theorem gaussianBubbleUpperBoundary_eq_spacelike {m s : ℝ} (hm : 0 < m) (hs : s < 0)
    (t : ℝ) : gaussianBubbleUpperBoundary t m s = gaussianBubbleContinuation t m (s : ℂ) := by
  unfold gaussianBubbleUpperBoundary gaussianNormalizedBubbleUpperBoundary
    gaussianBubbleContinuation gaussianNormalizedBubble
  rw [standardBubbleUpperBoundary_eq_spacelike hm hs]

theorem gaussian_bubble_rim_tendsto_all_real {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => gaussianBubbleContinuation t m ((s : ℂ) + (η * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussianBubbleRim t m s η)) := by
  by_cases hs : 0 ≤ s
  · exact gaussian_bubble_rim_tendsto ht hm hs hη
  have hs0 : s < 0 := lt_of_not_ge hs
  have hcut : (s : ℂ) ∈ bubbleCutDomain m := by
    left
    simpa only [Complex.ofReal_re] using hs0.trans (show (0 : ℝ) < 4 * m ^ 2 by positivity)
  have hr : gaussianBubbleRim t m s η = gaussianBubbleContinuation t m (s : ℂ) := by
    unfold gaussianBubbleRim
    rw [gaussianBubbleUpperBoundary_im_subthreshold (by nlinarith [sq_nonneg m]),
      Complex.ofReal_zero, mul_zero, zero_mul, add_zero]
    have he := Complex.re_add_im (gaussianBubbleUpperBoundary t m s)
    rw [gaussianBubbleUpperBoundary_im_subthreshold (by nlinarith [sq_nonneg m]),
      Complex.ofReal_zero, zero_mul, add_zero] at he
    exact he.trans (gaussianBubbleUpperBoundary_eq_spacelike hm hs0 t)
  rw [hr]
  have hc := (gaussian_bubble_continuation_holomorphic ht hm (s : ℂ) hcut).continuousAt
  apply hc.tendsto.comp
  have hp : Continuous (fun ε : ℝ => (s : ℂ) + (η * ε : ℝ) * I) := by fun_prop
  simpa only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero] using
    (hp.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

theorem gaussian_directed_E1_boundary_all_real {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => gaussianDirectedE1Bubble t m ((s : ℂ) + (η * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.directedEmbedding (gaussianBubbleRim t m s η))) := by
  have h := directedEmbedding_continuous.continuousAt.tendsto.comp
    (gaussian_bubble_rim_tendsto_all_real (s := s) ht hm hη)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hη0 : η ≠ 0 := by intro he; simp [he] at hη
  apply (gaussian_directed_E1_eq_continuation ht hm ?_).symm
  right
  simpa using mul_ne_zero hη0 hεpos.ne'

theorem gaussian_directed_E1_boundary_coefficient_all_real {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => (gaussianDirectedE1Bubble t m
      ((s : ℂ) + (η * ε : ℝ) * I)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussianBubbleRim t m s η)) :=
  continuous_fst.continuousAt.tendsto.comp (gaussian_directed_E1_boundary_all_real ht hm hη)

theorem gaussian_bubble_coefficient_jump_all_real {m : ℝ} (hm : 0 < m) (t s η : ℝ) :
    gaussianBubbleRim t m s η - gaussianBubbleRim t m s (-η) =
      if 4 * m ^ 2 < s then (η : ℂ) * I *
        (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (8 * Real.pi) : ℝ) else 0 := by
  split_ifs with hs
  · exact gaussian_bubble_coefficient_discontinuity hm hs t η
  · unfold gaussianBubbleRim
    rw [gaussianBubbleUpperBoundary_im_subthreshold (le_of_not_gt hs)]
    simp

theorem gaussian_bubble_jump_tendsto_all_real {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ =>
      gaussianBubbleContinuation t m ((s : ℂ) + (η * ε : ℝ) * I) -
        gaussianBubbleContinuation t m ((s : ℂ) + ((-η) * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (if 4 * m ^ 2 < s then (η : ℂ) * I *
        (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (8 * Real.pi) : ℝ) else 0)) := by
  have h := (gaussian_bubble_rim_tendsto_all_real (s := s) ht hm hη).sub
    (gaussian_bubble_rim_tendsto_all_real (s := s) (η := -η) ht hm
      (by simpa only [neg_sq] using hη))
  rwa [gaussian_bubble_coefficient_jump_all_real hm] at h

theorem gaussian_directed_E1_jump_tendsto_all_real {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ =>
      gaussianDirectedE1Bubble t m ((s : ℂ) + (η * ε : ℝ) * I) -
        gaussianDirectedE1Bubble t m ((s : ℂ) + ((-η) * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.directedEmbedding
        (if 4 * m ^ 2 < s then (η : ℂ) * I *
          (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (8 * Real.pi) : ℝ) else 0))) := by
  have h := (gaussian_directed_E1_boundary_all_real (s := s) ht hm hη).sub
    (gaussian_directed_E1_boundary_all_real (s := s) (η := -η) ht hm
      (by simpa only [neg_sq] using hη))
  rwa [← map_sub, gaussian_bubble_coefficient_jump_all_real hm] at h

theorem gaussian_bubble_coefficient_absorptive_all_real {m η : ℝ}
    (hm : 0 < m) (hη : η ^ 2 = 1) (t s : ℝ) :
    (gaussianBubbleRim t m s η - gaussianBubbleRim t m s (-η)) /
      (2 * (η : ℂ) * I) =
      ((if 4 * m ^ 2 < s then
        Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (16 * Real.pi)
        else 0 : ℝ) : ℂ) := by
  by_cases hs : 4 * m ^ 2 < s
  · simpa only [if_pos hs] using gaussian_bubble_coefficient_absorptive hm hs hη t
  · rw [gaussian_bubble_coefficient_jump_all_real hm]
    simp only [if_neg hs, zero_div, Complex.ofReal_zero]

theorem gaussian_bubble_directed_absorptive_all_real {m η : ℝ}
    (hm : 0 < m) (hη : η ^ 2 = 1) (t s : ℝ) :
    (Carrier.directedEmbedding (gaussianBubbleRim t m s η) -
      Carrier.directedEmbedding (gaussianBubbleRim t m s (-η))) *
        Carrier.carrierInverse (Carrier.directedEmbedding (2 * (η : ℂ) * I)) =
      Carrier.carrierScalar
        ((if 4 * m ^ 2 < s then
          Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (16 * Real.pi)
          else 0 : ℝ) : ℂ) := by
  rw [Carrier.carrierInverse_directed, ← map_sub, ← map_mul, ← div_eq_mul_inv,
    gaussian_bubble_coefficient_absorptive_all_real hm hη t s]
  apply Prod.ext
  · rfl
  · exact Complex.conj_ofReal _

end UV
