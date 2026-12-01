import UV.NeutralTipPositiveHeat
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The fixed-time kernel of the actual quartic neutral Friedrichs heat.
Its rows are obtained by smoothing the Green rows at half the heat time. -/
noncomputable section
namespace UV.OpticalPairVolume

open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open MeasureTheory Set Filter Real
open scoped Topology ComplexInnerProductSpace ComplexConjugate ENNReal

open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen
open private UV.OpticalPairVolume.gram_kernel from UV.NeutralTipRadialInverse
open private UV.SeamResummed.heat_diff UV.SeamResummed.slope_cont from UV.NeutralTipSlabVariation

private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

private theorem radial_const_integral (a : ℝ) : (∫ _ : ℝ,a ∂radialMeasure)=a := by
  rw [integral_const]
  simp [radialMeasure,measureReal_def]

private theorem green_abs_bound {r s : ℝ} (hr : r∈Ioc (0:ℝ) 1) (hs : s∈Ioc (0:ℝ) 1) :
    ‖neutralGreen r s‖≤1 := by
  rw [←UV.OpticalPairVolume.gram_kernel hr hs]
  apply (norm_integral_le_of_norm_le (integrable_const (1:ℝ)) ?_).trans_eq (radial_const_integral 1)
  exact ae_of_all _ fun t => by
    rw [norm_mul]
    exact mul_le_one₀ (neutral_primitive_bounds r t).2 (norm_nonneg _) (neutral_primitive_bounds s t).2

private def greenRowFunction (r s : ℝ) : ℂ :=
  if r∈Ioo (0:ℝ) 1 ∧ s∈Ioc (0:ℝ) 1 then (neutralGreen r s : ℂ) else 0

private theorem green_row_measurable (r : ℝ) : Measurable (greenRowFunction r) := by
  have hm : Measurable (neutralGreen r) := by
    unfold neutralGreen UV.OpticalPairVolume.outerSol
    fun_prop
  have hset : MeasurableSet {s : ℝ | r∈Ioo (0:ℝ) 1 ∧ s∈Ioc (0:ℝ) 1} := by
    by_cases hr : r∈Ioo (0:ℝ) 1
    · simpa only [hr,true_and] using (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))
    · simp [hr]
  exact (Complex.measurable_ofReal.comp hm).ite hset measurable_const

private theorem green_row_bound (r s : ℝ) : ‖greenRowFunction r s‖≤1 := by
  unfold greenRowFunction
  split
  · rename_i h
    rw [Complex.norm_real]
    exact green_abs_bound ⟨h.1.1,h.1.2.le⟩ h.2
  · simp

private theorem green_row_mem (r : ℝ) : MemLp (greenRowFunction r) 2 radialMeasure :=
  MemLp.of_bound (green_row_measurable r).aestronglyMeasurable 1
    (.of_forall (green_row_bound r))

private def greenRow (r : ℝ) : RadialL2 := (green_row_mem r).toLp (greenRowFunction r)

private theorem green_row_coe (r : ℝ) :
    (greenRow r:ℝ→ℂ) =ᵐ[radialMeasure] greenRowFunction r :=
  (green_row_mem r).coeFn_toLp

private theorem green_row_continuousOn : ContinuousOn greenRow (Ioo (0:ℝ) 1) := by
  intro r hr
  suffices h : ContinuousAt greenRow r from h.continuousWithinAt
  change Tendsto greenRow (𝓝 r) (𝓝 (greenRow r))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  suffices h : Tendsto (fun x => ‖greenRow x-greenRow r‖^2) (𝓝 r) (𝓝 0) by
    have hh := (continuous_sqrt.tendsto 0).comp h
    change Tendsto (fun x => sqrt (‖greenRow x-greenRow r‖^2)) (𝓝 r) (𝓝 (sqrt 0)) at hh
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh
  have eq (x : ℝ) : ‖greenRow x-greenRow r‖^2=
      ∫ s,‖greenRowFunction x s-greenRowFunction r s‖^2 ∂radialMeasure := by
    rw [radial_l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (greenRow x) (greenRow r),green_row_coe x,green_row_coe r] with s h hx hr'
    simp only [h,Pi.sub_apply,hx,hr']
  simp_rw [eq]
  have hzero : (∫ _ : ℝ,(0:ℝ) ∂radialMeasure)=0 := integral_zero ℝ ℝ
  rw [←hzero]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (4:ℝ))
  · exact .of_forall fun x => (((green_row_measurable x).sub
      (green_row_measurable r)).norm.pow_const 2).aestronglyMeasurable
  · exact .of_forall fun x => .of_forall fun s => by
      rw [Real.norm_of_nonneg (sq_nonneg _),show (4:ℝ)=2^2 by norm_num]
      apply pow_le_pow_left₀ (norm_nonneg _)
      linarith only [norm_sub_le (greenRowFunction x s) (greenRowFunction r s),
        green_row_bound x s, green_row_bound r s]
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hs
    have c : ContinuousAt (fun x => neutralGreen x s) r := by
      unfold neutralGreen UV.OpticalPairVolume.outerSol
      have cp : Continuous (fun x : ℝ => max x s) := continuous_id.max continuous_const
      have ci := cp.continuousAt.inv₀ (ne_of_gt (hs.1.trans_le (le_max_right r s)))
      exact ((continuous_id.min continuous_const).continuousAt.pow 2).mul
        ((ci.sub (cp.continuousAt.pow 2)).div_const 3)
    have g : Tendsto (fun x => greenRowFunction x s) (𝓝 r) (𝓝 (greenRowFunction r s)) := by
      rw [show greenRowFunction r s=(neutralGreen r s:ℂ) from if_pos ⟨hr,hs⟩]
      apply (Complex.continuous_ofReal.continuousAt.tendsto.comp c.tendsto).congr'
      filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      exact (if_pos ⟨hx,hs⟩).symm
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
      ((g.sub_const (greenRowFunction r s)).norm.pow 2)

private theorem complex_green_read_real (f : RealRadialL2) :
    (complexNeutralGreen (radialComplexLift f) : ℝ→ℂ) =ᵐ[radialMeasure]
      fun r => ⟪greenRow r,radialComplexLift f⟫ := by
  rw [complex_neutral_green_lift]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (neutralRadialGreenOperator f),
    radial_green_operator_apply f,radial_measure_eq_open ▸ ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
    with r h hG hr
  change radialComplexLift (neutralRadialGreenOperator f) r=(neutralRadialGreenOperator f r:ℂ) at h
  rw [h,hG,←integral_complex_ofReal,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [green_row_coe r,Complex.ofRealCLM.coeFn_compLpL f,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with s hrow hf hs
  change radialComplexLift f s=(f s:ℂ) at hf
  rw [RCLike.inner_apply,hrow,hf,show greenRowFunction r s=(neutralGreen r s:ℂ) from if_pos ⟨hr,hs⟩]
  simp only [Complex.ofReal_mul,Complex.conj_ofReal]
  ring

private theorem complex_green_read (f : RadialL2) :
    (complexNeutralGreen f : ℝ→ℂ) =ᵐ[radialMeasure] fun r => ⟪greenRow r,f⟫ := by
  let u := radialComplexLift (radialRealPart f)
  let v := radialComplexLift (radialImagPart f)
  have eq : f=u+Complex.I • v := (radial_complex_decompose f).symm
  rw [eq,map_add,map_smul]
  filter_upwards [Lp.coeFn_add (complexNeutralGreen u) (Complex.I • complexNeutralGreen v),
    Lp.coeFn_smul Complex.I (complexNeutralGreen v),
    complex_green_read_real (radialRealPart f),complex_green_read_real (radialImagPart f)] with r ha hs hu hv
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,inner_add_right,inner_smul_right]
  exact congrArg₂ (fun a b : ℂ => a+Complex.I*b) hu hv

private abbrev Op := RadialL2→L[ℂ]RadialL2

private def heatSlope (t : ℝ) : Op := cfc (dslope (inverseHeat t) 0) complexNeutralGreen

private theorem heat_slope_selfAdjoint (t : ℝ) : IsSelfAdjoint (heatSlope t) := cfc_predicate _ _

private theorem heat_factor (t : ℝ) : neutralFriedrichsHeat t=complexNeutralGreen*heatSlope t := by
  have hG := complex_neutral_green_isPositive.isSelfAdjoint
  have hS : ContinuousOn (dslope (inverseHeat t) 0) (spectrum ℝ complexNeutralGreen) :=
    (UV.SeamResummed.slope_cont (UV.SeamResummed.heat_diff t) 0).continuousOn
  let G := complexNeutralGreen
  calc
    _ = cfc (fun x => id x * dslope (inverseHeat t) 0 x) G := by
      apply cfc_congr
      intro x _
      simpa only [id_eq,sub_zero,inverseHeat,zero_div,expNegInvGlue.zero,smul_eq_mul] using
        (sub_smul_dslope (inverseHeat t) 0 x).symm
    _ = cfc id G * heatSlope t := cfc_mul id (dslope (inverseHeat t) 0) G continuousOn_id hS
    _ = _ := congrArg (· * heatSlope t) (cfc_id' ℝ G hG)

private def heatRow (t r : ℝ) : RadialL2 := heatSlope t (greenRow r)

private theorem heat_row_continuousOn (t : ℝ) : ContinuousOn (heatRow t) (Ioo (0:ℝ) 1) :=
  (heatSlope t).continuous.comp_continuousOn green_row_continuousOn

private theorem heat_row_read (t : ℝ) (f : RadialL2) :
    (neutralFriedrichsHeat t f : ℝ→ℂ) =ᵐ[radialMeasure] fun r => ⟪heatRow t r,f⟫ := by
  rw [heat_factor]
  filter_upwards [complex_green_read (heatSlope t f)] with r hr
  change complexNeutralGreen (heatSlope t f) r=_
  rw [hr,←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
    (heat_slope_selfAdjoint t).star_eq]
  rfl

/-- The kernel uses the half-time rows of the actual heat operator and
has the Lebesgue normalization of the half-density radial coordinate. -/
def neutralFriedrichsKernel (t r s : ℝ) : ℂ :=
  ⟪heatRow (t/2) r,heatRow (t/2) s⟫

theorem neutral_friedrichs_kernel_continuousOn (t : ℝ) :
    ContinuousOn (fun p : ℝ×ℝ => neutralFriedrichsKernel t p.1 p.2)
      (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  exact ((heat_row_continuousOn (t/2)).comp continuous_fst.continuousOn
    (fun _ hp => hp.1)).inner ((heat_row_continuousOn (t/2)).comp continuous_snd.continuousOn (fun _ hp => hp.2))

/-- The continuous kernel represents the same positive-time heat
operator on all complex L² inputs. -/
theorem neutral_friedrichs_kernel_action {t : ℝ} (ht : 0<t) (f : RadialL2) :
    (neutralFriedrichsHeat t f : ℝ→ℂ) =ᵐ[radialMeasure]
      fun r => ∫ s,neutralFriedrichsKernel t r s*f s ∂radialMeasure := by
  let τ := t/2
  have hp : 0<τ := half_pos ht
  have eq : neutralFriedrichsHeat t=neutralFriedrichsHeat τ*neutralFriedrichsHeat τ := by
    rw [←neutral_friedrichs_heat_semigroup hp hp,show τ+τ=t by dsimp [τ]; ring]
  rw [eq]
  filter_upwards [heat_row_read τ (neutralFriedrichsHeat τ f)] with r hr
  change neutralFriedrichsHeat τ (neutralFriedrichsHeat τ f) r=_
  rw [hr,←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
    (neutral_friedrichs_heat_selfAdjoint τ).star_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heat_row_read τ (heatRow τ r)] with s hs
  rw [RCLike.inner_apply,hs,inner_conj_symm]
  exact mul_comm _ _

private theorem heat_kernel_row_coe (t r : ℝ) :
    (fun s => conj (neutralFriedrichsHeat (t/2) (heatRow (t/2) r) s)) =ᵐ[radialMeasure]
      neutralFriedrichsKernel t r := by
  filter_upwards [heat_row_read (t/2) (heatRow (t/2) r)] with s hs
  rw [hs,inner_conj_symm]
  rfl

/-- The integral representative of the heat action is continuous at
every interior starting radius, for each L² input. -/
private theorem neutral_friedrichs_kernel_point_action (t r : ℝ) (f : RadialL2) :
    (∫ s,neutralFriedrichsKernel t r s*f s ∂radialMeasure)=
      ⟪heatRow (t/2) r,neutralFriedrichsHeat (t/2) f⟫ := by
  rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
    (neutral_friedrichs_heat_selfAdjoint (t/2)).star_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heat_kernel_row_coe t r] with s hs
  rw [RCLike.inner_apply,mul_comm,hs]

private theorem continuous_radial_nonnegative {f : ℝ→ℂ}
    (hc : ContinuousOn f (Ioo (0:ℝ) 1))
    (hae : ∀ᵐ r ∂radialMeasure, 0≤(f r).re ∧ (f r).im=0) :
    ∀ r∈Ioo (0:ℝ) 1, 0≤(f r).re ∧ (f r).im=0 := by
  rw [radial_measure_eq_open] at hae
  have hRe := Measure.eqOn_open_of_ae_eq (μ:=volume) (f:=fun r => min (f r).re 0) (g:=fun _ => 0)
    (hae.mono fun _ h => min_eq_right h.1) isOpen_Ioo
    (continuous_min.comp_continuousOn ((Complex.continuous_re.comp_continuousOn hc).prodMk continuousOn_const))
    continuousOn_const
  have hIm := Measure.eqOn_open_of_ae_eq (μ:=volume) (f:=fun r => (f r).im) (g:=fun _ => 0)
    (hae.mono fun _ h => h.2) isOpen_Ioo (Complex.continuous_im.comp_continuousOn hc) continuousOn_const
  exact fun r hr => ⟨min_eq_right_iff.mp (hRe hr),hIm hr⟩

private theorem cone_iff_radial_ae (f : RadialL2) :
    radiallyNonnegative f ↔ ∀ᵐ r ∂radialMeasure, 0≤(f r).re ∧ (f r).im=0 := by
  have hRe := Complex.reCLM.coeFn_compLpL f
  have hIm := Complex.imCLM.coeFn_compLpL f
  constructor
  · intro h
    have hr := (Lp.coeFn_nonneg _).2 h.1
    filter_upwards [hr,hRe,hIm,Lp.coeFn_zero ℝ 2 radialMeasure] with r hp hR hI h0
    change radialRealPart f r=(f r).re at hR
    change radialImagPart f r=(f r).im at hI
    rw [hR] at hp
    rw [h.2,h0,Pi.zero_apply] at hI
    exact ⟨hp,hI.symm⟩
  · intro h
    refine ⟨(Lp.coeFn_nonneg _).1 ?_,Lp.ext ?_⟩
    · filter_upwards [h,hRe] with r hp hR
      change radialRealPart f r=(f r).re at hR
      simpa only [hR] using hp.1
    · filter_upwards [h,hIm,Lp.coeFn_zero ℝ 2 radialMeasure] with r hp hI h0
      change radialImagPart f r=(f r).im at hI
      simp only [hI,hp.2,h0,Pi.zero_apply]

private theorem heat_pair_nonneg {t : ℝ} (ht : 0<t) {f : RadialL2}
    (hf : radiallyNonnegative f) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    let z := ⟪heatRow (t/2) r,neutralFriedrichsHeat (t/2) f⟫
    0≤z.re ∧ z.im=0 := by
  let F := fun r => ⟪heatRow (t/2) r,neutralFriedrichsHeat (t/2) f⟫
  have hc : ContinuousOn F (Ioo (0:ℝ) 1) := (heat_row_continuousOn _).inner continuousOn_const
  have hh := (cone_iff_radial_ae _).1 (neutral_friedrichs_heat_nonnegative ht hf)
  have hpos : 0<t/2 := half_pos ht
  have e : neutralFriedrichsHeat t=neutralFriedrichsHeat (t/2)*neutralFriedrichsHeat (t/2) := by
    rw [←neutral_friedrichs_heat_semigroup hpos hpos,add_halves]
  rw [e] at hh
  apply continuous_radial_nonnegative hc _ r hr
  filter_upwards [hh,heat_row_read (t/2) (neutralFriedrichsHeat (t/2) f)] with x h hx
  let w := neutralFriedrichsHeat (t/2) (neutralFriedrichsHeat (t/2) f)
  have h' : 0≤(w x).re ∧ (w x).im=0 := h
  exact ⟨by rw [show w x=F x from hx] at h'; exact h'.1,
    by rw [show w x=F x from hx] at h'; exact h'.2⟩

private theorem heat_indicator_nonnegative (A : Set ℝ) (hA : MeasurableSet A) :
    radiallyNonnegative (indicatorConstLp 2 hA (measure_ne_top radialMeasure A) (1:ℂ)) := by
  apply (cone_iff_radial_ae _).2
  filter_upwards [indicatorConstLp_coeFn (p:=2) (hs:=hA) (hμs:=measure_ne_top radialMeasure A) (c:=(1:ℂ))]
    with x hx
  rw [hx]
  by_cases h : x∈A <;> simp [h]

private theorem heat_row_test {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let q := neutralFriedrichsHeat (t/2) (heatRow (t/2) r)
    let z := ∫ s in A,q s ∂radialMeasure
    0≤z.re ∧ z.im=0 := by
  let τ := t/2
  let q := neutralFriedrichsHeat τ (heatRow τ r)
  let a : RadialL2 := indicatorConstLp 2 hA (measure_ne_top radialMeasure A) (1:ℂ)
  have ha : radiallyNonnegative a := heat_indicator_nonnegative A hA
  let w := ∫ s in A,q s ∂radialMeasure
  have e : (⟪a,q⟫:ℂ)=w := by
    have i := L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ q hA (1:ℂ) (measure_ne_top radialMeasure A)
    simpa only [RCLike.inner_apply,map_one,mul_one] using i
  have pair : (⟪heatRow τ r,neutralFriedrichsHeat τ a⟫:ℂ)=conj w := by
    rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
      (neutral_friedrichs_heat_selfAdjoint τ).star_eq]
    change (⟪q,a⟫:ℂ)=conj w
    rw [←e,inner_conj_symm]
  have hp := heat_pair_nonneg ht ha hr
  change 0≤⟪heatRow τ r,neutralFriedrichsHeat τ a⟫.re ∧
    ⟪heatRow τ r,neutralFriedrichsHeat τ a⟫.im=0 at hp
  rw [pair,Complex.conj_re,Complex.conj_im,neg_eq_zero] at hp
  exact hp

/-- The actual complex heat kernel has nonnegative real values on
the interior. Positivity on L² gives this pointwise via indicator tests. -/
theorem neutral_friedrichs_kernel_nonnegative {t r s : ℝ} (ht : 0<t)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    0≤(neutralFriedrichsKernel t r s).re ∧ (neutralFriedrichsKernel t r s).im=0 := by
  let q := neutralFriedrichsHeat (t/2) (heatRow (t/2) r)
  have iq : Integrable (q:ℝ→ℂ) radialMeasure :=
    (Lp.memLp q).integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have ire : Integrable (fun s => (q s).re) radialMeasure := Complex.reCLM.integrable_comp iq
  have iim : Integrable (fun s => (q s).im) radialMeasure := Complex.imCLM.integrable_comp iq
  have hre : 0 ≤ᵐ[radialMeasure] (fun s => (q s).re) := by
    apply ae_nonneg_of_forall_setIntegral_nonneg ire
    intro A hA _
    have h := integral_re (μ:=radialMeasure.restrict A) iq.integrableOn
    exact h.symm ▸ (heat_row_test ht hr A hA).1
  have him : (fun s => (q s).im) =ᵐ[radialMeasure] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun A _ _ => iim.integrableOn) ?_
    intro A hA _
    have h := integral_im (μ:=radialMeasure.restrict A) iq.integrableOn
    exact h.symm ▸ (heat_row_test ht hr A hA).2
  have h : ∀ᵐ s ∂radialMeasure,0≤(neutralFriedrichsKernel t r s).re ∧ (neutralFriedrichsKernel t r s).im=0 := by
    filter_upwards [hre,him,heat_kernel_row_coe t r] with x xre xim xrep
    change (q x).im=0 at xim
    change conj (q x)=_ at xrep
    rw [←xrep,Complex.conj_re,Complex.conj_im,neg_eq_zero]
    exact ⟨xre,xim⟩
  have hc : ContinuousOn (neutralFriedrichsKernel t r) (Ioo (0:ℝ) 1) :=
    continuousOn_const.inner (heat_row_continuousOn (t/2))
  exact continuous_radial_nonnegative hc h s hs

private def heatColumn (t r : ℝ) : RadialL2 :=
  neutralFriedrichsHeat (t/2) (heatRow (t/2) r)

private theorem heat_column_coe (t s : ℝ) :
    (heatColumn t s : ℝ→ℂ) =ᵐ[radialMeasure] fun r => neutralFriedrichsKernel t r s :=
  heat_row_read (t/2) (heatRow (t/2) s)

private theorem heat_column_pair (t r : ℝ) (f : RadialL2) :
    ⟪heatColumn t r,f⟫=∫ s,neutralFriedrichsKernel t r s*f s ∂radialMeasure := by
  rw [neutral_friedrichs_kernel_point_action,heatColumn,←ContinuousLinearMap.adjoint_inner_left,
    ←ContinuousLinearMap.star_eq_adjoint,(neutral_friedrichs_heat_selfAdjoint (t/2)).star_eq]

private theorem heat_display_continuousOn (t : ℝ) (f : RadialL2) :
    ContinuousOn (fun r => ⟪heatColumn t r,f⟫) (Ioo (0:ℝ) 1) :=
  ((neutralFriedrichsHeat (t/2)).continuous.comp_continuousOn (heat_row_continuousOn _)).inner continuousOn_const

private theorem heat_display_ae {t : ℝ} (ht : 0<t) (f : RadialL2) :
    (neutralFriedrichsHeat t f:ℝ→ℂ) =ᵐ[radialMeasure] fun r => ⟪heatColumn t r,f⟫ := by
  filter_upwards [neutral_friedrichs_kernel_action ht f] with r hr
  exact hr.trans (heat_column_pair t r f).symm

private theorem heat_on_column {a b s : ℝ} (ha : 0<a) (hb : 0<b) (hs : s∈Ioo (0:ℝ) 1) :
    neutralFriedrichsHeat a (heatColumn b s)=heatColumn (a+b) s := by
  apply ext_inner_right ℂ
  intro f
  have ae_eq : (fun r => ⟪heatColumn b r,neutralFriedrichsHeat a f⟫) =ᵐ[radialMeasure]
      fun r => ⟪heatColumn (a+b) r,f⟫ := by
    have e : neutralFriedrichsHeat (a+b) f=neutralFriedrichsHeat b (neutralFriedrichsHeat a f) := by
      rw [add_comm a b,neutral_friedrichs_heat_semigroup hb ha,ContinuousLinearMap.mul_apply]
    have h := heat_display_ae (add_pos ha hb) f
    rw [e] at h
    exact (heat_display_ae hb (neutralFriedrichsHeat a f)).symm.trans h
  have ao := ae_eq.filter_mono (le_of_eq (congrArg ae radial_measure_eq_open.symm))
  have eq := Measure.eqOn_open_of_ae_eq ao isOpen_Ioo
    (heat_display_continuousOn b (neutralFriedrichsHeat a f)) (heat_display_continuousOn (a+b) f)
  have h := (neutralFriedrichsHeat a).adjoint_inner_left f (heatColumn b s)
  rw [←ContinuousLinearMap.star_eq_adjoint,(neutral_friedrichs_heat_selfAdjoint a).star_eq] at h
  exact h.trans (eq hs)

/-- Chapman–Kolmogorov on the actual heat kernel, at every pair of
interior radii and positive times. -/
theorem neutral_friedrichs_kernel_compose {a b r s : ℝ} (ha : 0<a) (hb : 0<b)
    (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    (∫ x,neutralFriedrichsKernel a r x*neutralFriedrichsKernel b x s ∂radialMeasure)=
      neutralFriedrichsKernel (a+b) r s := by
  have eq : (∫ x,neutralFriedrichsKernel a r x*neutralFriedrichsKernel b x s ∂radialMeasure)=
      ⟪heatColumn a r,heatColumn b s⟫ := by
    rw [heat_column_pair]
    apply integral_congr_ae
    filter_upwards [heat_column_coe b s] with x hx
    rw [hx]
  rw [eq]
  change (fun r => ⟪heatColumn a r,heatColumn b s⟫) r =
    (fun r => neutralFriedrichsKernel (a+b) r s) r
  apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ isOpen_Ioo (heat_display_continuousOn a _) _ hr
  · apply Filter.Eventually.filter_mono (le_of_eq (congrArg ae radial_measure_eq_open.symm))
    have hc := heat_column_coe (a+b) s
    rw [←heat_on_column ha hb hs] at hc
    exact (heat_display_ae ha (heatColumn b s)).symm.trans hc
  · exact (heat_row_continuousOn ((a+b)/2)).inner continuousOn_const

/-- The actual regular radial ground wave is propagated by the
pointwise heat kernel, at every interior radius. -/
theorem neutral_friedrichs_kernel_ground {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) :
    (∫ s,neutralFriedrichsKernel t r s*(neutralEigenfunction neutralFrequency s : ℂ) ∂radialMeasure)=
      (exp (-(t*neutralFrequency^2))*neutralEigenfunction neutralFrequency r : ℝ) := by
  let u := neutralEigenfunction neutralFrequency
  let v := radialComplexLift neutralRegularMode
  have cv : (v:ℝ→ℂ) =ᵐ[radialMeasure] fun x => (u x:ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL neutralRegularMode,
      regularRadial_coe u (continuous_neutral_eigenfunction _)] with x h1 h2
    change v x=(neutralRegularMode x:ℂ) at h1
    change neutralRegularMode x=u x at h2
    rw [h1,h2]
  have ae_eq : (fun x => ⟪heatColumn t x,v⟫) =ᵐ[radialMeasure]
      fun x => ((exp (-(t*neutralFrequency^2))*u x:ℝ):ℂ) := by
    have e : neutralFriedrichsHeat t v=exp (-(t*neutralFrequency^2)) • v := neutral_ground_fixed_time ht
    filter_upwards [heat_display_ae ht v,Lp.coeFn_smul (exp (-(t*neutralFrequency^2))) v,cv] with x h1 h2 h3
    rw [e,h2,Pi.smul_apply,h3,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul] at h1
    exact h1.symm.trans (Complex.ofReal_mul _ _).symm
  have ao := ae_eq.filter_mono (le_of_eq (congrArg ae radial_measure_eq_open.symm))
  have h := Measure.eqOn_open_of_ae_eq ao isOpen_Ioo (heat_display_continuousOn t v)
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_neutral_eigenfunction _))).continuousOn
  have point := h hr
  change ⟪heatColumn t r,v⟫ = _ at point
  rw [heat_column_pair] at point
  exact (integral_congr_ae (cv.symm.mono fun x hx => congrArg (neutralFriedrichsKernel t r x * ·) hx)).trans point

end UV.OpticalPairVolume
