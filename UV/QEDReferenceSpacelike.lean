import UV.QEDReferenceJump

/-! The reference scalar on the full real invariant axis. The massive
subtraction is analytic on its actual cut domain; spacelike boundaries are
obtained by continuity, without restricting the spectral statement to s≥0. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

theorem qedReferenceScalar_holomorphic {m : ℝ} (hm : 0<m) (e : ℝ) :
    AnalyticOnNhd ℂ (qedReferenceScalar e m) (bubbleCutDomain m) := by
  have hi : DifferentiableOn ℂ (fun z => ∫ x in Icc (0 : ℝ) 1,
      (bubbleFeynmanWeight x : ℂ)*standardBubbleLog m z x) (bubbleCutDomain m) := by
    apply holomorphy_from_compact_graph_majorants (bubbleCutDomain_open m)
    · intro z _
      apply Measurable.aestronglyMeasurable
      unfold standardBubbleLog bubbleFeynmanWeight
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (standardBubbleLog_differentiableOn hm hx).const_mul _
    · intro K hK hsub
      obtain ⟨B,hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
        (standardBubbleLog_continuousOn hm hsub)
      refine ⟨fun _ => max 0 B, integrable_const _, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bubbleFeynmanWeight_bounds hx).1]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (by linarith [(bubbleFeynmanWeight_bounds hx).2])).trans
          ((hB (z,x) ⟨hz,hx⟩).trans (le_max_right _ _))
  apply DifferentiableOn.analyticOnNhd _ (bubbleCutDomain_open m)
  intro z hz
  exact (hi z hz).const_mul _

theorem standard_bubble_subthreshold_denominator_pos {m s x : ℝ} (hm : 0<m)
    (hs : s<4*m^2) (hx : x ∈ Icc (0 : ℝ) 1) :
    0<standardBubbleRealDenominator m s x := by
  have hw := bubbleFeynmanWeight_bounds hx
  unfold standardBubbleRealDenominator
  by_cases hs0 : 0 ≤ s
  · nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hw.2)]
  · have hp : bubbleFeynmanWeight x*s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw.1 (le_of_not_ge hs0)
    nlinarith [sq_pos_of_pos hm]

theorem standard_bubble_subthreshold_log_value {m s x : ℝ} (hm : 0<m)
    (hs : s<4*m^2) (hx : x ∈ Icc (0 : ℝ) 1) :
    standardBubbleLog m (s : ℂ) x=standardBubbleUpperLog m s x := by
  have hd := standard_bubble_subthreshold_denominator_pos hm hs hx
  have he : ((m^2 : ℝ) : ℂ)-(bubbleFeynmanWeight x : ℂ)*(s : ℂ) =
      (standardBubbleRealDenominator m s x : ℂ) := by
    simp only [standardBubbleRealDenominator, Complex.ofReal_sub, Complex.ofReal_mul]
  unfold standardBubbleLog standardBubbleUpperLog
  rw [he, ← Complex.ofReal_log (sq_nonneg m), ← Complex.ofReal_log hd.le]
  simp only [not_lt.mpr hd.le, if_false, add_zero,
    Complex.ofReal_sub]

theorem qed_reference_subthreshold_boundary_value {m s : ℝ} (hm : 0<m)
    (hs : s<4*m^2) (e : ℝ) :
    qedReferenceUpperBoundary e m s=qedReferenceScalar e m (s : ℂ) := by
  unfold qedReferenceUpperBoundary qedReferenceScalar
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [standard_bubble_subthreshold_log_value hm hs hx]

theorem qed_reference_nonpositive_boundary_im {m s : ℝ} (hm : 0<m)
    (hs : s ≤ 0) (e : ℝ) : (qedReferenceUpperBoundary e m s).im=0 := by
  have hcut : s<4*m^2 := lt_of_le_of_lt hs (by positivity)
  have hz : (s : ℂ) ∈ bubbleCutDomain m := Or.inl hcut
  rw [qed_reference_subthreshold_boundary_value hm hcut]
  have hc := qedReferenceScalar_conj hm e hz
  rw [Complex.conj_ofReal] at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  linarith

theorem qed_reference_spectrum_all_real {m : ℝ} (hm : 0<m) (e s : ℝ) :
    (qedReferenceUpperBoundary e m s).im =
      if 4*m^2<s then e^2/(12*Real.pi)*(1+2*m^2/s)*Real.sqrt (1-4*m^2/s) else 0 := by
  by_cases hs : 0 ≤ s
  · exact qed_reference_spectrum_with_threshold hm hs e
  · have hnon : s ≤ 0 := le_of_not_ge hs
    have hc : ¬4*m^2<s := by nlinarith [sq_nonneg m]
    rw [if_neg hc]
    exact qed_reference_nonpositive_boundary_im hm hnon e

theorem qed_reference_upper_boundary_all_real {m : ℝ} (hm : 0<m) (e s : ℝ) :
    Tendsto (fun ε : ℝ => qedReferenceScalar e m ((s : ℂ)+(ε : ℂ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (qedReferenceUpperBoundary e m s)) := by
  by_cases hs : 0 ≤ s
  · exact qed_reference_upper_boundary_tendsto hm hs e
  · have hcut : s<4*m^2 := lt_of_le_of_lt (le_of_not_ge hs) (by positivity)
    rw [qed_reference_subthreshold_boundary_value hm hcut]
    have hz : (s : ℂ) ∈ bubbleCutDomain m := Or.inl hcut
    have hi := ((qedReferenceScalar_holomorphic hm e) (s : ℂ) hz).continuousAt.tendsto
    have hc : Continuous (fun ε : ℝ => (s : ℂ)+(ε : ℂ)*I) := by fun_prop
    apply hi.comp
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

theorem qed_reference_lower_boundary_all_real {m : ℝ} (hm : 0<m) (e s : ℝ) :
    Tendsto (fun ε : ℝ => qedReferenceScalar e m ((s : ℂ)-(ε : ℂ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (conj (qedReferenceUpperBoundary e m s))) := by
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    (qed_reference_upper_boundary_all_real hm e s)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0<ε := hε
  have hz : (s : ℂ)+(ε : ℂ)*I ∈ bubbleCutDomain m := by
    right
    simpa using hεpos.ne'
  have href := qedReferenceScalar_conj hm e hz
  simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← sub_eq_add_neg] using href.symm

theorem qed_reference_rim_all_real {m η : ℝ} (hm : 0<m) (hη : η^2=1) (e s : ℝ) :
    Tendsto (fun ε : ℝ => qedReferenceScalar e m ((s : ℂ)+(η*ε : ℝ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (qedReferenceRim e m s η)) := by
  rcases sq_eq_one_iff.mp hη with hη | hη
  · subst η
    simpa [qedReferenceRim, Complex.re_add_im] using qed_reference_upper_boundary_all_real hm e s
  · subst η
    have hr : qedReferenceRim e m s (-1)=conj (qedReferenceUpperBoundary e m s) := by
      apply Complex.ext <;> simp [qedReferenceRim]
    rw [hr]
    simpa only [neg_one_mul, Complex.ofReal_neg, neg_mul, one_mul, sub_eq_add_neg] using
      qed_reference_lower_boundary_all_real hm e s

theorem qed_reference_directed_boundary_all_real {m η : ℝ}
    (hm : 0<m) (hη : η^2=1) (e s : ℝ) :
    Tendsto (fun ε : ℝ => Carrier.directedEmbedding
      (qedReferenceScalar e m ((s : ℂ)+(η*ε : ℝ)*I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.directedEmbedding (qedReferenceRim e m s η))) :=
  directedEmbedding_continuous.continuousAt.tendsto.comp (qed_reference_rim_all_real hm hη e s)

end UV
