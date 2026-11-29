import UV.ChargedBridgeEigenmode
import UV.ContinueWilsonVisitBudgetLaw

/-! Marginalization and normalization of the fluctuating marked return in
the Wilson budget. There is a single shared duration measure. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace UV.ChargedBridge

private def density (r L : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2*π*L)⁻¹ * exp (-L-r^2/L))

def durationMeasure (μ : Measure ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun L => ∫⁻ r, density r L ∂μ)

private theorem density_measurable : Measurable (Function.uncurry density) := by
  unfold Function.uncurry density
  fun_prop

/-- Tonelli on the short-duration interval for the actual marginal. -/
theorem duration_short_moment (μ : Measure ℝ) [SFinite μ] (a : ℝ) :
    (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-a)) ∂durationMeasure μ) =
      ∫⁻ r, shortReturn a r ∂μ := by
  let μL := volume.restrict (Ioo (0:ℝ) 1)
  let w := fun L : ℝ => ENNReal.ofReal (L^(-a))
  have hm : Measurable w := by dsimp [w]; fun_prop
  have hd := density_measurable
  rw [durationMeasure,restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self, ←restrict_Ioo_eq_restrict_Ioc,
    lintegral_withDensity_eq_lintegral_mul _ hd.lintegral_prod_left hm]
  calc
    _ = ∫⁻ L, ∫⁻ r, density r L * w L ∂μ ∂μL := by
      apply lintegral_congr
      intro L
      dsimp only [Pi.mul_apply]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ r, ∫⁻ L, density r L * w L ∂μL ∂μ := by
      apply lintegral_lintegral_swap
      exact ((hd.comp measurable_swap).mul (hm.comp measurable_fst)).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro r
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro L hL
      dsimp only [density,w]
      rw [wilson_marked_return_density r hL.1,ENNReal.ofReal_mul (rpow_nonneg hL.1.le _),mul_comm]

/-- The late-time mass is finite regardless of the midpoint distribution
for every finite midpoint law. -/
theorem duration_late_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    durationMeasure μ (Ici 1) < ⊤ := by
  rw [durationMeasure,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ioi.mpr (by norm_num : (0:ℝ)<1))]
  have hp : 1 ≤ 2*π := by linarith [pi_gt_three]
  have hbound (L : ℝ) (hL : L ∈ Ici (1:ℝ)) (r : ℝ) : density r L ≤ ENNReal.ofReal (exp (-L)) := by
    have hLp : (0:ℝ) < L := zero_lt_one.trans_le hL
    have hscale : 1 ≤ 2*π*L := one_le_mul_of_one_le_of_one_le hp hL
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ hscale)).trans
      (exp_le_exp.mpr (sub_le_self _ (div_nonneg (sq_nonneg _) hLp.le)))
  calc
    _ ≤ ∫⁻ L in Ici (1:ℝ), ENNReal.ofReal (exp (-L)) * μ univ := by
      apply setLIntegral_mono' measurableSet_Ici
      intro L hL
      simpa using lintegral_mono (hbound L hL)
    _ = (∫⁻ L in Ici (1:ℝ), ENNReal.ofReal (exp (-L))) * μ univ :=
      lintegral_mul_const' _ _ (measure_ne_top _ _)
    _ < ⊤ := by
      apply ENNReal.mul_lt_top _ (measure_lt_top _ _)
      have hi := (integrableOn_exp_neg_Ioi (0:ℝ)).mono_set (Ici_subset_Ioi.mpr (zero_lt_one : (0:ℝ)<1))
      rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (exp_pos (-x)).le)]
      exact ENNReal.ofReal_lt_top

/-- The free return has strictly positive total mass for every midpoint
probability. This holds before any finiteness or normalization test. -/
theorem duration_positive (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < durationMeasure μ univ := by
  rw [durationMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    setLIntegral_pos_iff density_measurable.lintegral_prod_left]
  have positive (L : ℝ) (hL : 0 < L) : 0 < ∫⁻ r, density r L ∂μ := by
    have measurable : Measurable (fun r => density r L) := density_measurable.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_pos_iff_support measurable]
    have hs : Function.support (fun r => density r L) = univ := by
      ext r
      simp only [Function.mem_support,mem_univ,iff_true]
      exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (inv_pos.mpr (by positivity)) (exp_pos _))
    rw [hs,measure_univ]; exact zero_lt_one
  have hs : Function.support (fun L => ∫⁻ r, density r L ∂μ) ∩ Ioi 0 = Ioi 0 := by
    ext L
    exact ⟨fun hh => hh.2, fun hh => ⟨(positive _ hh).ne',hh⟩⟩
  rw [hs]; simp

private theorem duration_ac (μ : Measure ℝ) :
    durationMeasure μ ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _

/-- One positive inverse short moment controls normalization at the tip. -/
theorem duration_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {a : ℝ} (ha : 0 ≤ a)
    (hshort : (∫⁻ r, shortReturn a r ∂μ) < ⊤) : IsFiniteMeasure (durationMeasure μ) := by
  let ν := durationMeasure μ
  have ht : ν (Iio 0) = 0 := duration_ac μ (by simp [Measure.restrict_apply measurableSet_Iio,Set.Iio_inter_Ioi])
  have h0 : ν {0} = 0 := ((duration_ac μ).trans Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (0:ℝ))
  have hlow : ν (Ioc 0 1) ≤ ∫⁻ r, shortReturn a r ∂μ := by
    rw [←duration_short_moment]
    calc
      _ = ∫⁻ _ in Ioc (0:ℝ) 1, (1:ℝ≥0∞) ∂ν := by simp
      _ ≤ _ := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro L hL
        exact le_trans (by norm_num : (1:ℝ≥0∞) ≤ ENNReal.ofReal 1)
          (ENNReal.ofReal_le_ofReal (one_le_rpow_of_pos_of_le_one_of_nonpos hL.1 hL.2 (neg_nonpos.mpr ha)))
  have cover : (univ : Set ℝ) ⊆ (Iio 0 ∪ {0}) ∪ (Ioc 0 1 ∪ Ici 1) := by
    intro x _
    rcases lt_trichotomy x 0 with hx|hx|hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · by_cases hh : x ≤ 1
      · exact Or.inr (Or.inl ⟨hx,hh⟩)
      · exact Or.inr (Or.inr (le_of_not_ge hh))
  constructor
  change ν univ < ⊤
  exact (measure_mono (μ := ν) cover).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(measure_union_le _ _).trans_lt (by simp [ht,h0]),
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hlow.trans_lt hshort,duration_late_finite μ⟩)⟩))

/-- Each finite photon order has the sharp midpoint inverse-distance
criterion provided the common free return is normalizable. -/
theorem duration_wilson_budget (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ r ∂μ, r ∈ Ioc (0:ℝ) 1) [IsFiniteMeasure (durationMeasure μ)] {n : ℕ} (hn : 0 < n) :
    (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂durationMeasure μ) < ⊤ ↔
      (∫⁻ r, ENNReal.ofReal (r^(-(n:ℝ))) ∂μ) < ⊤ := by
  have h0 := ((duration_ac μ).trans Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (0:ℝ))
  rw [wilson_budget_depth_iff _ hn, and_iff_right h0,neg_div,duration_short_moment,
    shared_midpoint_iff μ hμ (div_pos (Nat.cast_pos.mpr hn) (by norm_num)),
    show -2*((n:ℝ)/2) = -(n:ℝ) by ring]

end UV.ChargedBridge
