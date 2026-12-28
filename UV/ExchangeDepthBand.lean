import UV.ExchangeDepthWindow

/-! Uniform positive mass of a tip band with controlled oscillation, for every deterministic start time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
open scoped ENNReal

def band (ρ : ℝ) := Ioc ρ (3*ρ/2)

theorem tip_band :
    ∃ R>0, ∃ c>0, ∀ ρ∈Ioc (0:ℝ) R,
      c*ρ^5 ≤ (quarticRadiusLaw neutralChargeDensity).real (band ρ) := by
  letI := neutral_density_data.1
  have hp : 0<neutralTipValue^2 := sq_pos_of_pos actual_neutral_tip.1
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (neutral_density_data.2.2.2.2.eventually_const_lt (half_lt_self hp))
  change 0<ε at hε
  refine ⟨ε/2,by positivity,neutralTipValue^2/4,by positivity,?_⟩
  intro ρ hρ
  have p := hρ.1
  have e : band ρ ∩ Ioi (0:ℝ)=band ρ :=
    inter_eq_left.mpr fun _ hx => p.trans hx.1
  have b : ENNReal.ofReal (neutralTipValue^2/4*ρ^5) ≤
      quarticRadiusLaw neutralChargeDensity (band ρ) := by
    unfold quarticRadiusLaw
    rw [withDensity_apply _ (show MeasurableSet (band ρ) from measurableSet_Ioc),
      Measure.restrict_restrict (show MeasurableSet (band ρ) from measurableSet_Ioc),e]
    calc
      _ = ∫⁻ _ in band ρ, ENNReal.ofReal (ρ^4*(neutralTipValue^2/2)) := by
        rw [lintegral_const,Measure.restrict_apply_univ,band,Real.volume_Ioc,
          ←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (band ρ) from measurableSet_Ioc)] with r hr
        have d : neutralTipValue^2/2 < neutralChargeDensity r :=
          h (show r∈Ioo 0 ε from ⟨p.trans hr.1,by linarith only [hr.2,hρ.2,p]⟩)
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ p.le hr.1.le _) d.le
          (by positivity) (pow_nonneg (p.trans hr.1).le _))
  exact (ENNReal.toReal_ofReal (by positivity)).symm.le.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) b)

def eventBand {T : ℝ} (s ρ : ℝ) :=
  {r : RadialHistory T | r.val s∈band ρ ∧ osc r ≤ (2*ρ)⁻¹}

theorem meas_band {T : ℝ} (s ρ : ℝ) : MeasurableSet (eventBand (T:=T) s ρ) :=
  ((meas_read s) measurableSet_Ioc).inter (measurableSet_le osc_meas measurable_const)

theorem osc_tail {T : ℝ} (hT : 0<T) {ρ : ℝ} (hρ : 0<ρ) :
    (neutralContinuousRadialLaw hT).real {r | (2*ρ)⁻¹ < osc r} ≤
      ((∫ r,osc r^6 ∂neutralContinuousRadialLaw hT)*2^6)*ρ^6 := by
  let μ := neutralContinuousRadialLaw hT
  letI := neutral_continuous_radial_probability hT
  have h := mul_meas_ge_le_integral_of_nonneg (μ:=μ)
    (.of_forall fun r => (by positivity : 0≤osc r^6)) (osc_moment hT 6) ((2*ρ)⁻¹^6)
  have sub : {r : RadialHistory T | (2*ρ)⁻¹ < osc r} ⊆ {r | (2*ρ)⁻¹^6 ≤ osc r^6} :=
    fun r hr => pow_le_pow_left₀ (by positivity : 0≤(2*ρ)⁻¹) (show (2*ρ)⁻¹ ≤ osc r from le_of_lt hr) 6
  rw [inv_pow] at sub
  refine (measureReal_mono (μ:=μ) sub).trans ?_
  rw [inv_pow,inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  ring

theorem band_probability {T : ℝ} (hT : 0<T) :
    ∃ R>0, ∃ c>0, ∀ ρ∈Ioc (0:ℝ) R, ∀ s : ℝ,
      c*ρ^5 ≤ (neutralContinuousRadialLaw hT).real (eventBand s ρ) := by
  obtain ⟨R,hR,c,hc,h⟩ := tip_band
  let μ := neutralContinuousRadialLaw hT
  letI := neutral_continuous_radial_probability hT
  let D := (∫ r,osc r^6 ∂μ)*2^6
  have d : 0≤D := mul_nonneg (integral_nonneg fun r => by positivity) (by positivity)
  refine ⟨min R (c/2/(D+1)),by positivity,c/2,by positivity,?_⟩
  intro ρ hρ s
  have p := hρ.1
  have bound : D*ρ≤c/2 := by
    have z := (le_div_iff₀ (by positivity : 0<D+1)).mp (hρ.2.trans (min_le_right _ _))
    linarith
  have l := h ρ ⟨p,hρ.2.trans (min_le_left _ _)⟩
  rw [←neutral_continuous_radial_marginal hT s,map_measureReal_apply (meas_read s)
    (show MeasurableSet (band ρ) from measurableSet_Ioc)] at l
  have sub : (fun r : RadialHistory T => r.val s) ⁻¹' (band ρ) ⊆
      eventBand s ρ ∪ {r | (2*ρ)⁻¹ < osc r} := by
    intro r hr
    rcases le_or_gt (osc r) ((2*ρ)⁻¹) with e|e
    · exact Or.inl ⟨hr,e⟩
    · exact Or.inr e
  have v := l.trans ((measureReal_mono (μ:=μ) sub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (osc_tail hT p))))
  change c*ρ^5 ≤ μ.real (eventBand s ρ)+D*ρ^6 at v
  change c/2*ρ^5 ≤ μ.real (eventBand s ρ)
  linarith only [v,mul_le_mul_of_nonneg_right bound (pow_nonneg p.le 5)]

theorem band_path {T : ℝ} (hT : 0<T) {r : RadialHistory T} (hr : edgeControl r)
    {s t ρ : ℝ} (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T)
    (hρ : ρ∈Ioc (0:ℝ) (1/2)) (e : r∈eventBand s ρ)
    (h : |s-t| ≤ 6*ρ^8) : r.val t∈Icc (ρ/2) (2*ρ) := by
  have p := hρ.1
  have b : 6*ρ^8≤ρ^5 := by
    have z := pow_le_pow_left₀ p.le hρ.2 3
    nlinarith only [mul_le_mul_of_nonneg_right z (pow_nonneg p.le 5),pow_pos p 5]
  have cost := (path_window hT hr hs ht p (h.trans b)).trans
    (mul_le_mul_of_nonneg_right e.2 (sq_nonneg _))
  rw [show (2*ρ)⁻¹*ρ^2=ρ/2 by field_simp] at cost
  exact ⟨by linarith only [e.1.1,(abs_le.mp cost).2],by linarith only [e.1.2,(abs_le.mp cost).1]⟩

end UV.BandExchange
