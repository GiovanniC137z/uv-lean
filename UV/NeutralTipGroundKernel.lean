import UV.NeutralTipHeatKernel
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Comp

/-! Ground-state normalization of the actual neutral Friedrichs heat
kernel, with composition and the manuscript's stationary probability law. -/
noncomputable section
namespace UV.OpticalPairVolume

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology ComplexInnerProductSpace ComplexConjugate ENNReal

open private UV.OpticalPairVolume.heatColumn UV.OpticalPairVolume.heat_column_coe from UV.NeutralTipHeatKernel

private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private abbrev u := neutralEigenfunction neutralFrequency

private theorem ground_pos {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : 0<u r :=
  neutral_first_regular_mode.2.2.2.1 r hr

private theorem radial_ae_interior : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

private theorem heat_kernel_conj (t r s : ℝ) :
    conj (neutralFriedrichsKernel t r s)=neutralFriedrichsKernel t s r :=
  inner_conj_symm _ _

private theorem heat_kernel_integrable_mul (t r : ℝ) (f : RadialL2) :
    Integrable (fun s => neutralFriedrichsKernel t r s*f s) radialMeasure := by
  apply (L2.integrable_inner (UV.OpticalPairVolume.heatColumn t r) f).congr
  filter_upwards [UV.OpticalPairVolume.heat_column_coe t r] with s h
  rw [RCLike.inner_apply,h,heat_kernel_conj,mul_comm]

private theorem heat_kernel_real_symm (t r s : ℝ) :
    (neutralFriedrichsKernel t r s).re=(neutralFriedrichsKernel t s r).re :=
  (Complex.conj_re _).symm.trans (congrArg Complex.re (heat_kernel_conj t r s))

/-- The ground-state transition density with respect to radial
Lebesgue measure. It is used for interior endpoints and positive times. -/
def neutralGroundTransition (t r s : ℝ) : ℝ :=
  exp (t*neutralFrequency^2)*(neutralFriedrichsKernel t r s).re*u s/u r

theorem neutral_ground_transition_nonnegative {t r s : ℝ} (ht : 0<t)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) : 0≤neutralGroundTransition t r s := by
  exact div_nonneg (mul_nonneg (mul_nonneg (exp_nonneg _) (neutral_friedrichs_kernel_nonnegative ht hr hs).1)
    (ground_pos hs).le) (ground_pos hr).le

private theorem heat_kernel_ground_integrable (t r : ℝ) :
    Integrable (fun s => neutralFriedrichsKernel t r s*(u s:ℂ)) radialMeasure := by
  let v := radialComplexLift neutralRegularMode
  apply (heat_kernel_integrable_mul t r v).congr
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL neutralRegularMode,
    regularRadial_coe u (continuous_neutral_eigenfunction _)] with x h1 h2
  change v x=(neutralRegularMode x:ℂ) at h1
  change neutralRegularMode x=u x at h2
  rw [h1,h2]
private theorem heat_kernel_ground_real {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) :
    (∫ s,(neutralFriedrichsKernel t r s).re*u s ∂radialMeasure)=exp (-(t*neutralFrequency^2))*u r := by
  have i := heat_kernel_ground_integrable t r
  have e := integral_re i
  change (∫ x,(neutralFriedrichsKernel t r x*(u x:ℂ)).re ∂radialMeasure)=_ at e
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at e
  rw [neutral_friedrichs_kernel_ground ht hr] at e
  exact e.trans (Complex.ofReal_re _)

/-- The normalization is exact at every interior starting radius. -/
theorem neutral_ground_transition_mass {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) :
    (∫ s,neutralGroundTransition t r s ∂radialMeasure)=1 := by
  have e : neutralGroundTransition t r = fun s =>
      exp (t*neutralFrequency^2)*((neutralFriedrichsKernel t r s).re*u s)/u r := by
    funext s
    unfold neutralGroundTransition
    ring
  rw [e,integral_div,integral_const_mul,heat_kernel_ground_real ht hr,
    ←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul,div_self (ground_pos hr).ne']

/-- Detailed balance for the ground-state measure. Its normalized
version is the squared wave of the actual unit prepared radial mode. -/
theorem neutral_ground_transition_balance (t : ℝ) {r s : ℝ}
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    u r^2*neutralGroundTransition t r s=u s^2*neutralGroundTransition t s r := by
  unfold neutralGroundTransition
  rw [heat_kernel_real_symm t r s]
  field_simp [(ground_pos hr).ne',(ground_pos hs).ne']

theorem neutral_ground_transition_stationary {t s : ℝ} (ht : 0<t) (hs : s∈Ioo (0:ℝ) 1) :
    (∫ r,u r^2*neutralGroundTransition t r s ∂radialMeasure)=u s^2 := by
  have ae_eq := radial_ae_interior.mono fun r hr => neutral_ground_transition_balance t hr hs
  rw [integral_congr_ae ae_eq,integral_const_mul,neutral_ground_transition_mass ht hs,mul_one]

private theorem heat_kernel_real_compose {a b r s : ℝ} (ha : 0<a) (hb : 0<b)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    (∫ x,(neutralFriedrichsKernel a r x).re*(neutralFriedrichsKernel b x s).re ∂radialMeasure)=
      (neutralFriedrichsKernel (a+b) r s).re := by
  have i : Integrable (fun x => neutralFriedrichsKernel a r x*neutralFriedrichsKernel b x s) radialMeasure :=
    (heat_kernel_integrable_mul a r (UV.OpticalPairVolume.heatColumn b s)).congr
      ((UV.OpticalPairVolume.heat_column_coe b s).mono fun x hx => congrArg (neutralFriedrichsKernel a r x * ·) hx)
  have e := integral_re i
  change (∫ x,(neutralFriedrichsKernel a r x*neutralFriedrichsKernel b x s).re ∂radialMeasure)=_ at e
  rw [neutral_friedrichs_kernel_compose ha hb hr hs] at e
  refine (integral_congr_ae (radial_ae_interior.mono fun x hx => ?_)).trans e
  rw [Complex.mul_re,(neutral_friedrichs_kernel_nonnegative ha hr hx).2,zero_mul,sub_zero]

/-- Consistency of the actual positive transition densities in time. -/
theorem neutral_ground_transition_compose {a b r s : ℝ} (ha : 0<a) (hb : 0<b)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    (∫ x,neutralGroundTransition a r x*neutralGroundTransition b x s ∂radialMeasure)=
      neutralGroundTransition (a+b) r s := by
  let c := exp ((a+b)*neutralFrequency^2)*u s/u r
  have ae_eq := radial_ae_interior.mono fun x hx => show
      neutralGroundTransition a r x*neutralGroundTransition b x s=
        c*((neutralFriedrichsKernel a r x).re*(neutralFriedrichsKernel b x s).re) from by
    dsimp [c,neutralGroundTransition]
    rw [add_mul,exp_add]
    field_simp [(ground_pos hr).ne',(ground_pos hx).ne']
  rw [integral_congr_ae ae_eq,integral_const_mul,heat_kernel_real_compose ha hb hr hs]
  dsimp [c,neutralGroundTransition]
  ring

private theorem ground_transition_integrable (t r : ℝ) :
    Integrable (neutralGroundTransition t r) radialMeasure := by
  have h := Complex.reCLM.integrable_comp (heat_kernel_ground_integrable t r)
  have i : Integrable (fun s => (neutralFriedrichsKernel t r s).re*u s) radialMeasure := by
    refine h.congr (.of_forall fun s => ?_)
    change (neutralFriedrichsKernel t r s*(u s:ℂ)).re=_
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have j := (i.const_mul (exp (t*neutralFrequency^2))).div_const (u r)
  refine j.congr (.of_forall fun s => ?_)
  change exp (t*neutralFrequency^2)*((neutralFriedrichsKernel t r s).re*u s)/u r =
    neutralGroundTransition t r s
  unfold neutralGroundTransition
  rw [mul_assoc]

private def transitionDensity (t r s : ℝ) : ℝ≥0∞ :=
  (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1).piecewise
    (fun p => ENNReal.ofReal (neutralGroundTransition t p.1 p.2)) 0 (r,s)

private theorem transition_density_measurable (t : ℝ) :
    Measurable (Function.uncurry (transitionDensity t)) := by
  let D : Set (ℝ×ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
  have hg (f : ℝ×ℝ→ℝ) (c : Continuous f) : ContinuousOn (fun p => u (f p)) D :=
    ((continuous_neutral_eigenfunction _).comp c).continuousOn
  have hK := Complex.continuous_re.comp_continuousOn (neutral_friedrichs_kernel_continuousOn t)
  have h : ContinuousOn (fun p : ℝ×ℝ => neutralGroundTransition t p.1 p.2) D :=
    (((continuousOn_const.mul hK).mul (hg Prod.snd continuous_snd)).div
      (hg Prod.fst continuous_fst) fun _ hp => (ground_pos hp.1).ne')
  exact (ENNReal.continuous_ofReal.comp_continuousOn h).measurable_piecewise continuousOn_const
    (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem transition_density_point (t : ℝ) {r s : ℝ}
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    transitionDensity t r s=ENNReal.ofReal (neutralGroundTransition t r s) := by
  have h : (r,s)∈Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := ⟨hr,hs⟩
  simp only [transitionDensity,Set.piecewise,if_pos h]

private theorem transition_density_ae (t : ℝ) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    transitionDensity t r =ᵐ[radialMeasure] fun s => ENNReal.ofReal (neutralGroundTransition t r s) :=
  radial_ae_interior.mono fun _ hs => transition_density_point t hr hs

/-- The probability transition on the physical open interval. Viewed
as a kernel on the real line, exterior starting points are absorbing. -/
def neutralGroundKernel (t : ℝ) : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))
    ((Kernel.const ℝ radialMeasure).withDensity (transitionDensity t)) Kernel.id

theorem neutral_ground_kernel_interior (t : ℝ) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    neutralGroundKernel t r = radialMeasure.withDensity (fun s => ENNReal.ofReal (neutralGroundTransition t r s)) := by
  rw [neutralGroundKernel,Kernel.piecewise_apply,if_pos hr,
    Kernel.withDensity_apply _ (transition_density_measurable t),Kernel.const_apply]
  exact withDensity_congr_ae (transition_density_ae t hr)

theorem neutral_ground_kernel_markov {t : ℝ} (ht : 0<t) : IsMarkovKernel (neutralGroundKernel t) := by
  refine ⟨fun r => ?_⟩
  by_cases hr : r∈Ioo (0:ℝ) 1
  · refine ⟨?_⟩
    rw [neutral_ground_kernel_interior t hr,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rw [←ofReal_integral_eq_lintegral_ofReal (ground_transition_integrable t r)
      (radial_ae_interior.mono fun s hs => neutral_ground_transition_nonnegative ht hr hs),
      neutral_ground_transition_mass ht hr,ENNReal.ofReal_one]
  · rw [neutralGroundKernel,Kernel.piecewise_apply,if_neg hr]
    infer_instance

private theorem ground_transition_product_integrable {a b r s : ℝ} (ha : 0<a) (hb : 0<b)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    Integrable (fun x => neutralGroundTransition a r x * neutralGroundTransition b x s) radialMeasure := by
  let k := fun x => neutralFriedrichsKernel a r x * neutralFriedrichsKernel b x s
  have i : Integrable k radialMeasure := (heat_kernel_integrable_mul a r (UV.OpticalPairVolume.heatColumn b s)).congr
    ((UV.OpticalPairVolume.heat_column_coe b s).mono fun x hx => congrArg (neutralFriedrichsKernel a r x * ·) hx)
  let c := exp ((a+b)*neutralFrequency^2)*u s/u r
  have hi : Integrable (fun x => c*(k x).re) radialMeasure :=
    (Complex.reCLM.integrable_comp i).const_mul c
  refine hi.congr (radial_ae_interior.mono fun x hx => ?_)
  dsimp [k,c,neutralGroundTransition]
  rw [add_mul,exp_add,(neutral_friedrichs_kernel_nonnegative ha hr hx).2,
    (neutral_friedrichs_kernel_nonnegative hb hx hs).2,zero_mul,sub_zero]
  field_simp [(ground_pos hr).ne',(ground_pos hx).ne']

private theorem density_lintegral_compose {a b r s : ℝ} (ha : 0<a) (hb : 0<b)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    (∫⁻ x, transitionDensity a r x*transitionDensity b x s ∂radialMeasure)=transitionDensity (a+b) r s := by
  have e : ∀ᵐ x ∂radialMeasure, transitionDensity a r x*transitionDensity b x s =
      ENNReal.ofReal (neutralGroundTransition a r x * neutralGroundTransition b x s) := by
    filter_upwards [transition_density_ae a hr,radial_ae_interior] with x hx hx'
    change transitionDensity a r x = ENNReal.ofReal (neutralGroundTransition a r x) at hx
    rw [hx,transition_density_point b hx' hs,
      ENNReal.ofReal_mul (neutral_ground_transition_nonnegative ha hr hx')]
  rw [lintegral_congr_ae e,←ofReal_integral_eq_lintegral_ofReal (ground_transition_product_integrable ha hb hr hs)
    (radial_ae_interior.mono fun x hx => mul_nonneg (neutral_ground_transition_nonnegative ha hr hx)
      (neutral_ground_transition_nonnegative hb hx hs)),neutral_ground_transition_compose ha hb hr hs]
  exact (transition_density_point (a+b) hr hs).symm

private theorem density_row (t : ℝ) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    neutralGroundKernel t r = radialMeasure.withDensity (transitionDensity t r) := by
  rw [neutralGroundKernel,Kernel.piecewise_apply,if_pos hr,
    Kernel.withDensity_apply _ (transition_density_measurable t),Kernel.const_apply]

private theorem measurable_density_row (t r : ℝ) : Measurable (transitionDensity t r) :=
  (transition_density_measurable t).comp (measurable_const.prodMk measurable_id)

/-- The positive-time probability kernels compose as measures. -/
theorem neutral_ground_kernel_compose {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    neutralGroundKernel b ∘ₖ neutralGroundKernel a = neutralGroundKernel (a+b) := by
  ext r A hA
  rw [Kernel.comp_apply' _ _ _ hA]
  by_cases hr : r∈Ioo (0:ℝ) 1
  · rw [density_row a hr,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_density_row a r)
        ((neutralGroundKernel b).measurable_coe hA),
      density_row (a+b) hr,withDensity_apply _ hA]
    calc
      _ = ∫⁻ x, ∫⁻ s in A,transitionDensity a r x*transitionDensity b x s ∂radialMeasure ∂radialMeasure := by
        apply lintegral_congr_ae
        filter_upwards [radial_ae_interior] with x hx
        rw [Pi.mul_apply,density_row b hx,withDensity_apply _ hA,lintegral_const_mul
          _ (measurable_density_row b x)]
      _ = ∫⁻ s in A, ∫⁻ x,transitionDensity a r x*transitionDensity b x s ∂radialMeasure ∂radialMeasure :=
        lintegral_lintegral_swap (((measurable_density_row a r).comp measurable_fst).mul
          (transition_density_measurable b)).aemeasurable
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae radial_ae_interior] with s hs
        exact density_lintegral_compose ha hb hr hs
  · have outside (t : ℝ) : neutralGroundKernel t r=Kernel.id r := by
      rw [neutralGroundKernel,Kernel.piecewise_apply,if_neg hr]
    rw [outside a,Kernel.lintegral_id,outside b,outside (a+b)]

open UV.OpticalCurrentCone UV.NeutralTipCharge

private def preparedWeight (r : ℝ) := ENNReal.ofReal (r^4*neutralProfile r^2)

private theorem prepared_weight_measurable : Measurable preparedWeight :=
  ((measurable_id.pow_const 4).mul (neutral_profile_normalized.1.pow_const 2)).ennreal_ofReal

private theorem prepared_weight_measure :
    quarticRadiusLaw neutralChargeDensity=radialMeasure.withDensity preparedWeight := by
  have eq : (fun r => ENNReal.ofReal (r^4*neutralChargeDensity r)) =
      (Ioc (0:ℝ) 1).indicator preparedWeight := by
    funext r
    by_cases hr : r∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem hr]
      simp only [neutralChargeDensity,physicalTipDensity,indicator_of_mem hr,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,preparedWeight]
    · simp [neutralChargeDensity,physicalTipDensity,indicator_of_notMem hr]
  have cut : Ioc (0:ℝ) 1∩Ioi (0:ℝ)=Ioc (0:ℝ) 1 :=
    inter_eq_left.mpr fun _ h => h.1
  rw [quarticRadiusLaw,eq,withDensity_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,cut]

private theorem prepared_weight_balance (t : ℝ) {r s : ℝ}
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    preparedWeight r*transitionDensity t r s=preparedWeight s*transitionDensity t s r := by
  have h (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
      x^4*neutralProfile x^2=
        u x^2/(sqrt (∫ y,y^4*regularProfile y^2 ∂interior))^2 := by
    unfold neutralProfile regularProfile
    rw [div_pow,div_pow]
    have k : x^4*(u x^2/(x^2)^2)=u x^2 := by field_simp [hx.1.ne']
    rw [←mul_div_assoc,k]
  unfold preparedWeight
  rw [transition_density_point t hr hs,transition_density_point t hs hr,
    ←ENNReal.ofReal_mul (by positivity : 0≤r^4*neutralProfile r^2),
    ←ENNReal.ofReal_mul (by positivity : 0≤s^4*neutralProfile s^2),h r hr,h s hs]
  congr 1
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,neutral_ground_transition_balance t hr hs]

private theorem density_lintegral_stationary {t s : ℝ} (ht : 0<t) (hs : s∈Ioo (0:ℝ) 1) :
    (∫⁻ r,preparedWeight r*transitionDensity t r s ∂radialMeasure)=preparedWeight s := by
  have q := (neutral_ground_kernel_markov ht).isProbabilityMeasure s
  have mass : neutralGroundKernel t s univ=1 := q.measure_univ
  rw [density_row t hs,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at mass
  rw [lintegral_congr_ae (radial_ae_interior.mono fun r hr => prepared_weight_balance t hr hs),
    lintegral_const_mul _ (measurable_density_row t s),mass,mul_one]

/-- Stationarity as measures for the same normalized quartic ground law
used in the marked one-hop threshold. -/
theorem neutral_ground_kernel_stationary {t : ℝ} (ht : 0<t) :
    (quarticRadiusLaw neutralChargeDensity).bind (neutralGroundKernel t) =
      quarticRadiusLaw neutralChargeDensity := by
  ext A hA
  rw [Measure.bind_apply hA (neutralGroundKernel t).aemeasurable,prepared_weight_measure,
    lintegral_withDensity_eq_lintegral_mul _ prepared_weight_measurable ((neutralGroundKernel t).measurable_coe hA),
    withDensity_apply _ hA]
  calc
    _ = ∫⁻ r, ∫⁻ s in A,preparedWeight r*transitionDensity t r s ∂radialMeasure ∂radialMeasure := by
      apply lintegral_congr_ae
      filter_upwards [radial_ae_interior] with r hr
      rw [Pi.mul_apply,density_row t hr,withDensity_apply _ hA,lintegral_const_mul _ (measurable_density_row t r)]
    _ = ∫⁻ s in A, ∫⁻ r,preparedWeight r*transitionDensity t r s ∂radialMeasure ∂radialMeasure :=
      lintegral_lintegral_swap ((prepared_weight_measurable.comp measurable_fst).mul
        (transition_density_measurable t)).aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae radial_ae_interior] with s hs
      exact density_lintegral_stationary ht hs

end UV.OpticalPairVolume
