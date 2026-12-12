import UV.ClosedFinishKernel

/-! The normalized ground transition, including its precise Lebesgue
weights, is dominated at positive time by the flat quartic product. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

open private prepared_weight_measure prepared_weight_measurable preparedWeight transitionDensity
  density_row transition_density_point from UV.NeutralTipGroundKernel
open private base_eq from UV.NeutralTipGridClock
private local instance : IsProbabilityMeasure (quarticRadiusLaw neutralChargeDensity) := neutral_density_data.1

private def flat (r : ℝ) := ENNReal.ofReal (r^4*5)

theorem neutral_flat_density : quarticRadiusLaw flatProfile=radialMeasure.withDensity flat := by
  have eq : (fun r => ENNReal.ofReal (r^4*flatProfile r)) =
      (Iic (1:ℝ)).indicator flat := by
    funext r
    by_cases hr : r ∈ Iic (1:ℝ) <;> simp [hr,flatProfile,flat]
  have cut : Iic (1:ℝ)∩Ioi 0=Ioc 0 1 := by ext; simp [and_comm]
  rw [quarticRadiusLaw,eq,withDensity_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,cut]

private theorem weights_bound {δ T : ℝ} (hd : 0<δ) :
    ∃ C : ℝ≥0,∀ {t r s : ℝ}, δ≤t → t≤T → r∈Ioo (0:ℝ) 1 → s∈Ioo (0:ℝ) 1 →
      preparedWeight r*transitionDensity t r s ≤ (C:ℝ≥0∞)*(flat r*flat s) := by
  obtain ⟨_,_,_,⟨D,hD,cap⟩,_⟩ := neutral_density_data
  let K := ((δ/2)/2)⁻¹^4
  let E := neutralFrequency^2
  let C := exp (T*E)*K*D/25
  have hC : 0≤C := by unfold C K; positivity
  refine ⟨⟨C,hC⟩,?_⟩
  intro t r s ht hT hr hs
  let u := neutralEigenfunction neutralFrequency
  let Y := neutralFriedrichsKernel t r s
  let a := fun x => x^2*neutralProfile x
  have prof (x) (hx : x∈Ioo (0:ℝ) 1) : |a x|≤x^2*sqrt D := by
    have hi : x∈Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
    have q := cap x hx.1
    simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem hi,Complex.norm_real,
      Real.norm_eq_abs,sq_abs] at q
    rw [abs_of_nonneg (sq_nonneg (neutralProfile x))] at q
    rw [show a x=x^2*neutralProfile x from rfl,abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left ((le_sqrt (abs_nonneg _) hD).mpr ((sq_abs _).trans_le q)) (sq_nonneg _)
  have rel : a r*u s/u r=a s := by
    rw [show a r=_ from base_eq hr,show a s=_ from base_eq hs]
    unfold u
    have nz := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
    rw [div_mul_eq_mul_div,mul_comm (neutralEigenfunction _ r),div_right_comm,
      mul_div_cancel_right₀ _ nz]
  have eq : r^4*neutralProfile r^2 * neutralGroundTransition t r s =
      exp (t*E)*Y.re*a r*a s := by
    change _ * (exp (t*E)*Y.re*u s/u r) = _
    rw [←rel]
    ring
  rw [preparedWeight,transition_density_point t hr hs,←ENNReal.ofReal_mul (by positivity),eq,
    ←ENNReal.ofReal_eq_coe_nnreal hC,flat,flat,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ |exp (t*E)*Y.re*a r*a s| := le_abs_self _
    _ ≤ exp (T*E)*(K*r^2*s^2)*(r^2*sqrt D)*(s^2*sqrt D) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (exp_pos _).le]
      have p := (Complex.abs_re_le_norm Y).trans (neutral_kernel_separated hd ht hr hs)
      have e := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT (sq_nonneg neutralFrequency))
      gcongr
      · exact prof r hr
      · exact prof s hs
    _ = C * (r^4*5 * (s^4*5)) := by unfold C;linear_combination exp (T*E)*K*r^4*s^4*(sq_sqrt hD)

theorem neutral_ground_pair_bound {δ : ℝ} (hd : 0<δ) (T : ℝ) :
    ∃ C : ℝ≥0, ∀ t∈Icc δ T,neutralGroundPairLaw t ≤
      C • (quarticRadiusLaw flatProfile).prod (quarticRadiusLaw flatProfile) := by
  obtain ⟨C,bd⟩ := weights_bound (T:=T) hd
  refine ⟨C,fun t ht => Measure.le_iff.mpr ?_⟩
  letI := neutral_ground_kernel_markov (hd.trans_le ht.1)
  have ae : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  intro S hS
  rw [neutralGroundPairLaw,Measure.compProd_apply hS,Measure.smul_apply,Measure.prod_apply hS]
  change (∫⁻ r, neutralGroundKernel t r (Prod.mk r ⁻¹' S) ∂quarticRadiusLaw neutralChargeDensity) ≤
    (C:ℝ≥0∞) * _
  have mf : Measurable flat := by unfold flat;fun_prop
  rw [prepared_weight_measure,lintegral_withDensity_eq_lintegral_mul _ prepared_weight_measurable
      (Kernel.measurable_kernel_prodMk_left hS),←lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    neutral_flat_density]
  have ms : Measurable (fun r => radialMeasure.withDensity flat (Prod.mk r ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  rw [lintegral_withDensity_eq_lintegral_mul _ mf (measurable_const.mul ms)]
  apply lintegral_mono_ae
  filter_upwards [ae] with r hr
  have hy : MeasurableSet (Prod.mk r ⁻¹' S) := measurable_prodMk_left hS
  rw [Pi.mul_apply,Pi.mul_apply,density_row t hr,withDensity_apply _ hy,withDensity_apply _ hy,
    ←lintegral_const_mul' (preparedWeight r) _ ENNReal.ofReal_ne_top,←lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ←lintegral_const_mul' (flat r) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae ae] with s hs
  rw [mul_left_comm (flat r)]
  exact bd ht.1 ht.2 hr hs

end UV.OpticalPairVolume
