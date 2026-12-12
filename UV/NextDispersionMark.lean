import UV.NextDispersionRate

/-! Angular averaging of the rectangular displacement. Equality in distribution
of the three coordinate components and unit length suffice for the variance. -/
noncomputable section
open MeasureTheory Set Real Filter
namespace UV.DispersionNodes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem component_second (u : Fin 3 → Ω → ℝ) (hm : ∀ i, Measurable (u i))
    (hu : ∀ᵐ x ∂μ, (∑ j, u j x ^ 2) = 1)
    (hs : ∀ i j, μ.map (u i) = μ.map (u j)) (i : Fin 3) :
    (∫ x, u i x ^ 2 ∂μ) = 1/3 := by
  have hi (j : Fin 3) (_ : j ∈ Finset.univ) : Integrable (fun x => u j x ^ 2) μ := by
    refine (integrable_const (1:ℝ)).mono' ((hm j).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hu] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (Finset.single_le_sum (f:=fun k => u k x ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_eq hx
  have he (j : Fin 3) : (∫ x, u j x ^ 2 ∂μ) = ∫ x, u i x ^ 2 ∂μ := by
    have hv (k : Fin 3) : (∫ t, t^2 ∂μ.map (u k)) = ∫ x, u k x ^ 2 ∂μ :=
      integral_map (hm k).aemeasurable (by fun_prop)
    rw [←hv j, ←hv i, hs j i]
  have h := integral_congr_ae hu
  rw [integral_finset_sum _ hi] at h
  simp only [he, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    integral_const] at h
  norm_num at h
  linarith

theorem phase_displacement (θ : ℝ) :
    ‖Complex.exp ((θ:ℂ)*Complex.I) - 1‖^2 = 2*(1-cos θ) := by
  rw [←Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
  nlinarith [sin_sq_add_cos_sq θ]

/-- Product expectation for a spatial unit direction and an independent
exponential separation. The mark retains its full complex Wilson phase. -/
theorem rectangular_mark {E : ℝ} (he : 0 < E) (ω ℓ : ℝ)
    (u : Fin 3 → Ω → ℝ) (hm : ∀ i, Measurable (u i))
    (hu : ∀ᵐ x ∂μ, (∑ j, u j x ^ 2) = 1)
    (hs : ∀ i j, μ.map (u i) = μ.map (u j)) (i : Fin 3) :
    (∫ t in Ioi (0:ℝ), E*exp (-E*t) * ∫ x,
      ‖((ℓ * u i x : ℝ) : ℂ) * (Complex.exp (((ω*t:ℝ):ℂ)*Complex.I) - 1)‖^2 ∂μ) =
      2*ℓ^2/3 * (ω^2/(ω^2+E^2)) := by
  rw [← rectangular_excursion he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [norm_mul, mul_pow, phase_displacement, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    integral_mul_const, integral_const_mul, component_second u hm hu hs i]
  ring

/-- The maximum is attained at finite streaming mass, and each strictly
interior positive target has solutions on both sides of that maximizer.
Only a positive return at one mass above m is needed for existence. -/
theorem oddMoment_two_branches {h : ℝ → ℝ} {m : ℝ}
    (hn : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    (hi : IntegrableOn (fun t => exp (-m*t)*h t/t) (Ioi (0:ℝ)))
    {u : ℝ} (hu : m < u)
    (hk : 0 < ∫ t in Ioi (0:ℝ), exp (-u*t) * h t) :
    ∃ w > m, 0 < oddMoment h m w ∧ IsMaxOn (oddMoment h m) (Ici m) w ∧
      ∀ M ∈ Ioo 0 (oddMoment h m w),
        (∃ a ∈ Ioo m w, oddMoment h m a = M) ∧
        (∃ b ∈ Ioi w, oddMoment h m b = M) := by
  let f := oddMoment h m
  have h0 : f m = 0 := by simp [f,oddMoment]
  have h1 : 0 < f u := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hk
  obtain ⟨_,hc,hl⟩ := oddMoment_analytic hn hi
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds h1))
  have hU : u ≤ max L u := le_max_right _ _
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hu.le.trans hU)) (hc.mono Icc_subset_Ici_self)
  have hw' : 0 < f w := h1.trans_le (hmax ⟨hu.le,hU⟩)
  have hmw : m < w := hw.1.lt_of_ne (fun he => hw'.ne' (by rw [←he,h0]))
  refine ⟨w,hmw,hw',?_,?_⟩
  · intro x hx
    rcases le_total x (max L u) with ha|ha
    · exact hmax ⟨hx,ha⟩
    exact (le_of_lt (hL x ((le_max_left _ _).trans ha))).trans (hmax ⟨hu.le,hU⟩)
  intro M hM
  have hM0 : 0 < M := hM.1
  have hMw : M < f w := hM.2
  obtain ⟨a,ha,hea⟩ := intermediate_value_Icc hmw.le (hc.mono Icc_subset_Ici_self)
    (show M ∈ Icc (f m) (f w) from ⟨h0.le.trans hM0.le, hMw.le⟩)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hM0))
  have hwR : w ≤ max R w := le_max_right _ _
  obtain ⟨b,hb,heb⟩ := intermediate_value_Icc' hwR
    (hc.mono (fun _ hx => hmw.le.trans hx.1))
    (show M ∈ Icc (f (max R w)) (f w) from ⟨le_of_lt (hR _ (le_max_left _ _)), hMw.le⟩)
  refine ⟨⟨a,⟨ha.1.lt_of_ne ?_,ha.2.lt_of_ne ?_⟩,hea⟩,⟨b,hb.1.lt_of_ne ?_,heb⟩⟩
  · rintro rfl
    exact hM0.ne (h0.symm.trans hea)
  · rintro rfl
    exact hMw.ne' hea
  · rintro rfl
    exact hMw.ne' heb

end UV.DispersionNodes
