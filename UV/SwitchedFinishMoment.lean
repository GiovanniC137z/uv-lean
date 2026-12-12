import UV.SwitchedFinishCompare

/-! Turning the cone comparison into arbitrarily high normalized
moments of the actual two-time transition law. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode hiding barrier
open UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge UV.OpticalCurrentCone
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal NNReal Topology
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
private abbrev u := neutralEigenfunction neutralFrequency
private abbrev E := neutralFrequency^2
private abbrev G := complexNeutralGreen
private abbrev P := neutralFriedrichsHeat

open private groundLaw on_interval pair_interior prepared_density Z wave wave_coe from UV.NeutralTipHeatIncrement
open private cone_iff_radial_ae from UV.NeutralTipHeatKernel
open private prepared_weight_measure prepared_weight_measurable density_row
  measurable_density_row transition_density_ae heat_kernel_integrable_mul from UV.NeutralTipGroundKernel
open private barrier from UV.SwitchedFinishBarrier
open private smooth_neutral_mode from UV.OpticalVolumeHeatLaw

private local instance : IsProbabilityMeasure groundLaw := neutral_density_data.1
private theorem marked_integral {t : ℝ} (ht:0<t) {f g:ℝ→ℝ} {v w:RadialL2}
    (wv:∀ᵐ r ∂radialMeasure,w r=(f r*u r:ℝ)) (vv:∀ᵐ r ∂radialMeasure,v r=(g r*u r:ℝ))
    (i:Integrable (fun x=>f x.1*g x.2) (neutralGroundPairLaw t)) :
    (∫ x,f x.1*g x.2 ∂neutralGroundPairLaw t)=(exp (t*E)/Z)*(⟪w,P t v⟫).re := by
  letI := neutral_ground_kernel_markov ht
  have read : (⟪w,P t v⟫).re=∫ r,f r*u r*(P t v r).re ∂radialMeasure := by
    rw [L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner (𝕜:=ℂ) w (P t v))]
    apply integral_congr_ae
    filter_upwards [wv] with r h
    change RCLike.re (inner ℂ (w r) (P t v r))=_
    rw [RCLike.inner_apply,h,Complex.conj_ofReal,RCLike.re_eq_complex_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  rw [neutralGroundPairLaw,Measure.integral_compProd i]
  change (∫ r,∫ s,f r*g s ∂neutralGroundKernel t r ∂quarticRadiusLaw neutralChargeDensity)=_
  rw [prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,read,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [on_interval,neutral_friedrichs_kernel_action ht v] with r hr h
  change P t v r = _ at h
  rw [density_row t hr,integral_withDensity_eq_integral_toReal_smul (measurable_density_row t r)
    ((transition_density_ae t hr).mono fun s hs => hs ▸ ENNReal.ofReal_lt_top) _,
    prepared_density hr,smul_eq_mul,h,←RCLike.re_eq_complex_re,←integral_re (heat_kernel_integrable_mul t r v),
    ←integral_const_mul,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [transition_density_ae t hr,on_interval,vv] with s hw hs hv
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul,
    hv,RCLike.re_eq_complex_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  unfold neutralGroundTransition
  have ur := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
  field_simp [ur]

private def lower (a r:ℝ) := exp (-(a*r))

private theorem cross (a:ℝ) (ha:0<a) (r:ℝ) (hr:0<r) :
    lower a r*barrier a r≤2 := by
  rw [lower,barrier,mul_add,←exp_add,neg_add_cancel,exp_zero,←exp_add]
  linarith only [exp_le_one_iff.mpr (show -(a*r)+ -(a*r)≤0 by nlinarith)]

private theorem paired_exp {t a:ℝ} (ht:0<t) (ha:0<a) :
    let μ := neutralGroundPairLaw t
    let B := 2*∫ r,u r^2 ∂radialMeasure
    (∫ x,exp (a*|x.2-x.1|) ∂μ) ≤ (exp (t*E)/Z) * (2*(exp (t*(9*a^2))*B)) := by
  intro μ B
  letI := neutral_ground_pair_probability ht
  have cu : Continuous u := (smooth_neutral_mode neutralFrequency).continuous
  obtain ⟨f,d,p,q,v⟩ := switched_barrier ha
  change ∀ᵐ r ∂radialMeasure,G f r=(barrier a r*u r:ℝ) at v
  let w := wave (fun r=>lower a r*u r) (by unfold lower;fun_prop)
  have wv : ∀ᵐ r ∂radialMeasure,w r=(lower a r*u r:ℝ) := wave_coe _ _
  have wp : radiallyNonnegative w := by
    apply (cone_iff_radial_ae _).mpr
    filter_upwards [wv,on_interval] with r hw hr
    rw [hw,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨mul_nonneg (exp_pos _).le (neutral_first_regular_mode.2.2.2.1 r hr).le,rfl⟩
  have a0 : (⟪w,G f⟫).re≤B := by
    rw [L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner (𝕜:=ℂ) w (G f))]
    unfold B
    rw [←integral_const_mul]
    have i : Integrable (fun r=>2*u r^2) radialMeasure := by
      exact (((continuous_const.mul (cu.pow 2)).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    apply integral_mono_ae (L2.integrable_inner (𝕜:=ℂ) w (G f)).re i
    filter_upwards [wv,v,on_interval] with r e g hr
    simp only [RCLike.inner_apply,e,g,Complex.conj_ofReal,RCLike.re_eq_complex_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact (by convert mul_le_mul_of_nonneg_right (cross a ha r hr.1) (sq_nonneg (u r)) using 1;ring)
  have up := (switched_heat_comparison ht (by positivity) wp p d q).trans
    (mul_le_mul_of_nonneg_left a0 (exp_pos _).le)
  have symm : (⟪G f,P t w⟫).re=(⟪w,P t (G f)⟫).re := by
    rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
      show star (P t)=P t from (neutral_friedrichs_heat_selfAdjoint t).star_eq,
      ←Complex.conj_re (⟪w,P t (G f)⟫),inner_conj_symm]
  have int {F:ℝ×ℝ→ℝ} (c:Continuous F) : Integrable F μ := by
    obtain ⟨M,b⟩ := (isCompact_Icc (a:=((0:ℝ),(0:ℝ))) (b:=((1:ℝ),(1:ℝ)))).exists_bound_of_continuousOn c.continuousOn
    apply Integrable.of_bound c.aestronglyMeasurable M
    filter_upwards [pair_interior t] with x h
    exact b x ⟨⟨h.1.1.le,h.2.1.le⟩,⟨h.1.2.le,h.2.2.le⟩⟩
  have i := int (F:=fun x=>lower a x.1*barrier a x.2) (by unfold lower barrier;fun_prop)
  have j := int (F:=fun x=>barrier a x.1*lower a x.2) (by unfold lower barrier;fun_prop)
  refine (integral_mono (int (by fun_prop)) (i.add j) ?_).trans ?_
  · intro x
    change exp (a*|x.2-x.1|) ≤ lower a x.1*barrier a x.2+barrier a x.1*lower a x.2
    rcases le_total x.1 x.2 with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)]
      apply le_trans _ (le_add_of_nonneg_right (by unfold barrier lower;positivity))
      rw [lower,barrier,mul_add,←exp_add,show -(a*x.1)+a*x.2=a*(x.2-x.1) by ring]
      exact le_add_of_nonneg_right (by positivity)
    · rw [abs_of_nonpos (sub_nonpos.mpr l)]
      apply le_trans _ (le_add_of_nonneg_left (by unfold barrier lower;positivity))
      rw [lower,barrier,add_mul,←exp_add,show a*x.1+ -(a*x.2)=a* -(x.2-x.1) by ring]
      exact le_add_of_nonneg_right (by positivity)
  simp only [Pi.add_apply]
  rw [integral_add i j]
  unfold μ
  rw [marked_integral ht wv v i,marked_integral ht v wv j,symm,←mul_add,←two_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up (by norm_num))
    (by unfold Z;positivity)

end UV.OpticalPairVolume
