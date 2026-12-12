import UV.ClosedFinishLag
/-! A lower bound at the early radius after requiring a late radius
bounded away from the tip. This uses no pointwise lower estimate for
a killed Brownian kernel. The upper estimate makes the omitted
late event too small to absorb the early ground marginal. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private local instance : IsProbabilityMeasure (quarticRadiusLaw neutralChargeDensity) := neutral_density_data.1

private theorem late_exception (C : ℝ≥0) {b : ℝ} (hb : 0<b) :
    ∃ u>0, (C:ℝ≥0∞)*quarticRadiusLaw flatProfile (Iio u) ≤ ENNReal.ofReal b := by
  let μ := quarticRadiusLaw flatProfile
  let s (n : ℕ) := Iio (1/((n:ℝ)+1))
  have hd : Antitone s := by
    intro i j h; apply Iio_subset_Iio
    gcongr
  have t := tendsto_measure_iInter_atTop (μ:=μ) (s:=s)
    (fun _ => measurableSet_Iio.nullMeasurableSet) hd ⟨0,measure_ne_top _ _⟩
  have zero : μ (⋂ i, s i) = 0 := by
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply (MeasurableSet.iInter (fun _ => measurableSet_Iio))]
    apply measure_mono_null _ (measure_empty (μ:=volume))
    rintro x ⟨h,hx⟩
    change 0<x at hx
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hx).exists
    exact (not_lt_of_ge hn.le) (mem_iInter.mp h n)
  have m := ENNReal.Tendsto.const_mul (a:=(C:ℝ≥0∞)) t (Or.inr ENNReal.coe_ne_top)
  rw [zero,mul_zero] at m
  obtain ⟨n,hn⟩ := (m.eventually_lt_const (ENNReal.ofReal_pos.mpr hb)).exists
  exact ⟨_,one_div_pos.mpr (show 0<(n:ℝ)+1 by positivity),hn.le⟩

private theorem quartic_tip_budget (C : ℝ≥0) :
    ∃ a>0, ∃ u>0, ∀ A:Set ℝ, MeasurableSet A → A⊆Ioo 0 a →
      (C:ℝ≥0∞)*(quarticRadiusLaw flatProfile A*quarticRadiusLaw flatProfile (Iio u)) ≤
      quarticRadiusLaw neutralChargeDensity A/2 := by
  have p := pow_pos actual_neutral_tip.1 2
  obtain ⟨a,ha,low⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (neutral_density_data.2.2.2.2.eventually_const_lt (half_lt_self p))
  obtain ⟨u,hu,hu'⟩ := late_exception C (show 0<neutralTipValue^2/20 by positivity)
  refine ⟨min a 1,lt_min ha zero_lt_one,u,hu,?_⟩
  intro A mA hA
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hu' (zero_le _)).trans ?_
  have sub : A⊆Ioi 0 := fun _ h => (hA h).1
  simp only [quarticRadiusLaw,withDensity_apply _ mA,Measure.restrict_restrict mA,
    inter_eq_left.mpr sub]
  rw [mul_comm,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,div_eq_mul_inv _ (2:ℝ≥0∞),mul_comm _ (2:ℝ≥0∞)⁻¹,
    ←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem mA] with r hr
  obtain ⟨hr0,hra,hr1⟩ := show 0<r ∧ r<a ∧ r<1 from ⟨(hA hr).1,lt_min_iff.mp (hA hr).2⟩
  have h := low (show r∈Ioo 0 a from ⟨hr0,hra⟩)
  change neutralTipValue^2/2<neutralChargeDensity r at h
  rw [flatProfile,indicator_of_mem (show r∈Iic (1:ℝ) from hr1.le),
    ←ENNReal.ofReal_mul (by positivity),show (2:ℝ≥0∞)⁻¹=ENNReal.ofReal ((2:ℝ)⁻¹) by simp,
    ←ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left h.le (show 0≤r^4 by positivity)])

/-- The actual moving ground law retains at least half of its early
marginal arbitrarily near zero, even with the selected late band. -/
theorem neutral_radial_pair_lower {T δ : ℝ} (hT : 0<T) (hd : 0<δ) :
    ∃ a>0, ∃ u>0, ∀ s∈Icc 0 T, ∀ t∈Icc 0 T, δ≤t-s →
      (2:ℝ≥0∞)⁻¹ • (quarticRadiusLaw neutralChargeDensity).restrict (Ioo 0 a) ≤
      ((neutralContinuousRadialLaw hT).restrict {p|u≤p.val t}).map (fun p => p.val s) := by
  obtain ⟨C,upper⟩ := neutral_radial_pair_domination hT hd
  obtain ⟨a,ha,u,hu,drop⟩ := quartic_tip_budget C
  refine ⟨a,ha,u,hu,?_⟩
  intro s hs t ht gap
  let μ := neutralContinuousRadialLaw hT
  let ν := quarticRadiusLaw neutralChargeDensity
  have m (x) : Measurable (fun p : RadialHistory T => p.val x) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  apply Measure.le_iff.mpr
  intro S hS
  let A := S ∩ Ioo 0 a
  have mA : MeasurableSet A := hS.inter measurableSet_Ioo
  let R := {p:RadialHistory T|p.val s∈S} ∩ {p|u≤p.val t}
  let B := (fun p:RadialHistory T => (p.val s,p.val t)) ⁻¹' (A ×ˢ Iio u)
  have loss := upper s hs t ht gap (A ×ˢ Iio u)
  rw [Measure.map_apply ((m s).prodMk (m t)) (mA.prod measurableSet_Iio),Measure.smul_apply,
    Measure.prod_prod] at loss
  have bad : μ B ≤ ν A/2 := loss.trans (drop A mA inter_subset_right)
  have all : ν A ≤ μ R + ν A/2 := by
    conv_lhs => unfold ν; rw [←neutral_continuous_radial_marginal hT s,Measure.map_apply (m s) mA]
    have sub : {p:RadialHistory T|p.val s∈A} ⊆ R∪B := by
      intro p hp
      rcases le_or_gt u (p.val t) with h|h
      · exact Or.inl ⟨hp.1,h⟩
      · exact Or.inr ⟨hp,h⟩
    exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_left bad _))
  rw [Measure.smul_apply,Measure.restrict_apply hS,Measure.map_apply (m s) hS,Measure.restrict_apply (m s hS)]
  change (2:ℝ≥0∞)⁻¹*ν A ≤ μ R
  rw [mul_comm,←div_eq_mul_inv]
  apply ENNReal.le_of_add_le_add_right (show ν A/2≠⊤ by finiteness)
  rw [ENNReal.add_halves]
  exact all

end UV.OpticalPairVolume
