import UV.NeutralTipContinuousCharge
import UV.NeutralTipCellCoulombForm

/-! Exponential bound for the integrated inverse radius on every uniform grid.
The proof keeps the stationary ground state and its actual transition law.
The heat loss over a step pays for its inverse-radius weight by a bound on
the Volterra energy coordinate of each half-step. -/

noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.OpticalCurrentCone UV.NeutralTipCharge
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private heatSlope heat_factor heat_slope_selfAdjoint from UV.NeutralTipHeatKernel
open private UV.SeamResummed.slope_cont UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
private abbrev P := neutralFriedrichsHeat
private abbrev G := complexNeutralGreen
private abbrev B := complexNeutralVolterra

private abbrev Q (h : ℝ) := heatSlope (h/2)
private abbrev U (h : ℝ) := neutralFriedrichsHeat (h/2)

/-- The short-time clock increment is capped only to keep each
multiplication bounded. The cap disappears on every positive path. -/
def neutralClockStep (h r : ℝ) := min (1:ℝ) (max 0 (h*(1+r⁻¹)/16))

private theorem exp_bound {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : exp x ≤ 1+2*x := by
  have k := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ))
    (sub_nonneg.mpr h.2) h.1 (by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] at k
  nlinarith [mul_le_mul_of_nonneg_left (show exp 1≤3 by linarith [exp_one_lt_d9]) h.1]

private theorem clock_bound {h r : ℝ} (hh : 0<h) (hr : r∈Ioo (0:ℝ) 1) :
    exp (neutralClockStep h r) ≤ 1+h/(4*r) := by
  have rp := hr.1
  rw [neutralClockStep,max_eq_right (by positivity)]
  refine (exp_bound ⟨by positivity,min_le_left ..⟩).trans ?_
  have hi : 1 ≤ r⁻¹ := one_le_inv₀ rp |>.mpr hr.2.le
  rw [show h/(4*r)=h*r⁻¹/4 by ring]
  linarith [min_le_right (1:ℝ) (h*(1+r⁻¹)/16),mul_le_mul_of_nonneg_left hi hh.le]

private theorem heat_op_bound {h : ℝ} (hh : 0<h) :
    U h*U h + h • (Q h*U h) ≤ 1 := by
  let p := inverseHeat (h/2)
  let q := dslope p 0
  have cp : ContinuousOn p (spectrum ℝ G) := (UV.SeamResummed.heat_diff _).continuous.continuousOn
  have cq : ContinuousOn q (spectrum ℝ G) :=
    (UV.SeamResummed.slope_cont (UV.SeamResummed.heat_diff _) 0).continuousOn
  change cfc p G*cfc p G + h • (cfc q G*cfc p G) ≤ 1
  rw [←cfc_mul p p G cp cp,←cfc_mul q p G cq cp,←cfc_const_mul h _ G (cq.mul cp),
    ←cfc_add G _ _ (cp.mul cp) (continuousOn_const.mul (cq.mul cp))]
  apply cfc_le_one
  intro x hx
  have ge := spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    complex_neutral_green_isPositive) hx
  have z : p 0=0 := by simp [p,inverseHeat,expNegInvGlue.zero]
  rcases eq_or_lt_of_le ge with he|hp
  · subst x; simp [z]
  have e : p x=exp (-(h/2)/x) := inverseHeat_positive_energy hp (half_pos hh)
  dsimp only [q]
  rw [dslope_of_ne _ hp.ne',slope_def_field,z,sub_zero,sub_zero,e]
  have eq : ∀ y : ℝ, y*y+h*(y/x*y)=(h/x+1)*(y*y) := by intro y; ring
  rw [eq,←exp_add,show -(h/2)/x+-(h/2)/x=-(h/x) by ring,exp_neg,←div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr (add_one_le_exp _)

private theorem riesz_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x,x⟫).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _

private theorem heat_energy_bound {h : ℝ} (hh : 0<h) (x : RadialL2) :
    ‖U h x‖^2 + h * ‖B.adjoint (Q h x)‖^2 ≤ ‖x‖^2 := by
  have energy : ⟪Q h (U h x),x⟫ = ⟪B.adjoint (Q h x),B.adjoint (Q h x)⟫ := by
    rw [←(Q h).adjoint_inner_right,(heat_slope_selfAdjoint (h/2)).adjoint_eq]
    rw [show U h=G*Q h from heat_factor _]
    change ⟪B (B.adjoint (Q h x)),Q h x⟫ = _
    exact (B.adjoint_inner_right _ _).symm
  have sq : ⟪U h (U h x),x⟫=⟪U h x,U h x⟫ := by
    rw [←ContinuousLinearMap.adjoint_inner_left,(neutral_friedrichs_heat_selfAdjoint (h/2)).adjoint_eq]
  have k := ((ContinuousLinearMap.le_def ..).mp (heat_op_bound hh)).2 x
  change 0≤(⟪((1:RadialL2→L[ℂ]RadialL2)-(U h*U h+h • (Q h*U h))) x,x⟫).re at k
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_sub_left,inner_add_left,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_left,RCLike.ofReal_eq_complex_ofReal,
    Complex.conj_ofReal,energy,sq,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,riesz_sq,riesz_sq,riesz_sq] at k
  exact sub_nonneg.mp k


private theorem interior_ae : ∀ᵐ r ∂radialMeasure, r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

private def budget (h : ℝ) (x : RadialL2) (r : ℝ) :=
  ‖U h x r‖^2+h*‖B.adjoint (Q h x)‖^2

private theorem budget_data {h : ℝ} (hh : 0<h) (x : RadialL2) :
    Integrable (budget h x) radialMeasure ∧
    (∫ r,budget h x r ∂radialMeasure) ≤ ‖x‖^2 ∧
    ∀ᵐ r ∂radialMeasure,exp (neutralClockStep h r)*‖U h x r‖^2 ≤ budget h x r := by
  have l2 := L2.integrable_inner (𝕜:=ℂ) (U h x) (U h x)
  have ii : Integrable (fun r => ‖U h x r‖^2) radialMeasure := by
    simp_rw [←riesz_sq]
    exact l2.re
  refine ⟨ii.add (integrable_const _),?_,?_⟩
  · have e : (∫ r,‖U h x r‖^2 ∂radialMeasure)=‖U h x‖^2 := by
      rw [←riesz_sq,L2.inner_def,←RCLike.re_eq_complex_re,←integral_re l2]
      exact integral_congr_ae (.of_forall fun _ => (riesz_sq _).symm)
    unfold budget
    rw [integral_add ii (integrable_const _),e,integral_const]
    simpa [radialMeasure,measureReal_def] using heat_energy_bound hh x
  · filter_upwards [interior_ae,complex_neutral_volterra_tip_bound (B.adjoint (Q h x))] with r hr hb
    have e : U h x=B (B.adjoint (Q h x)) := congrArg (fun A : RadialL2→L[ℂ]RadialL2 => A x) (heat_factor _)
    have b : ‖U h x r‖^2 ≤ 4*r*‖B.adjoint (Q h x)‖^2 := by
      rw [e]
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      rw [mul_pow,mul_pow,Real.sq_sqrt hr.1.le]; norm_num
    refine (mul_le_mul_of_nonneg_right (clock_bound hh hr) (sq_nonneg _)).trans ?_
    unfold budget
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    have p := hr.1
    refine (mul_le_mul_of_nonneg_left b (by positivity : 0≤h/(4*r))).trans_eq ?_
    field_simp

private theorem weighted_contraction {h : ℝ} (w : ℝ→ℝ) (budget : RadialL2→ℝ→ℝ)
    (budget_data : ∀ x : RadialL2, Integrable (budget x) radialMeasure ∧
      (∫ r,budget x r ∂radialMeasure) ≤ ‖x‖^2 ∧
      ∀ᵐ r ∂radialMeasure,exp (w r)*‖U h x r‖^2 ≤ budget x r)
    (x v : RadialL2) (hv : ∀ᵐ r ∂radialMeasure, ‖v r‖≤exp (w r)*‖U h x r‖) :
    ‖U h v‖ ≤ ‖x‖ := by
  let y := U h v
  have read : ‖y‖^2 = ∫ r, (⟪v r,U h y r⟫).re ∂radialMeasure := by
    rw [←riesz_sq,show ⟪y,y⟫=⟪v,U h y⟫ from by
      rw [←(U h).adjoint_inner_right,(neutral_friedrichs_heat_selfAdjoint (h/2)).adjoint_eq],
      L2.inner_def,←RCLike.re_eq_complex_re,←integral_re (L2.integrable_inner (𝕜:=ℂ) v _)]
  obtain ⟨ix,bx,ax⟩ := budget_data x
  obtain ⟨iy,by',ay⟩ := budget_data y
  have k : ‖y‖^2 ≤ ∫ r,(budget x r+budget y r)/2 ∂radialMeasure := by
    rw [read]
    apply integral_mono_ae (L2.integrable_inner (𝕜:=ℂ) v (U h y)).re ((ix.add iy).div_const _)
    filter_upwards [hv,ax,ay] with r hr hx hy
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans ?_))
    rw [Pi.add_apply]
    nlinarith only [hx,hy,mul_nonneg (exp_nonneg (w r))
      (sq_nonneg (‖U h x r‖-‖U h y r‖))]
  rw [integral_div,integral_add ix iy] at k
  change ‖y‖≤_
  nlinarith [norm_nonneg x]


/-- A half-step on each side of the positive weight is contractive.
The energy loss exactly absorbs the singular part of the weight. -/
theorem neutral_clock_sandwich {h : ℝ} (hh : 0<h) (x v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure, ‖v r‖≤exp (neutralClockStep h r)*‖U h x r‖) :
    ‖U h v‖ ≤ ‖x‖ := by
  exact weighted_contraction _ _ (budget_data hh) x v hv

open private density_row measurable_density_row transition_density_ae prepared_weight_measure
  prepared_weight_measurable preparedWeight from UV.NeutralTipGroundKernel
open private groundNormalizer from UV.NeutralTipComplexTransfer
private abbrev E := neutralFrequency^2
private abbrev base (r : ℝ) := r^2*neutralProfile r
private abbrev ground := quarticRadiusLaw neutralChargeDensity
private local instance : IsProbabilityMeasure ground := neutral_density_data.1

private def Represents (h : ℝ) (x : RadialL2) (f : ℝ → ℝ) :=
  (U h x : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (↑(base r*f r):ℂ)

private theorem base_eq {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    base r=neutralEigenfunction neutralFrequency r/groundNormalizer := by
  unfold base neutralProfile regularProfile groundNormalizer
  rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.1.ne')]
  rfl
private theorem apply_real_smul (A : RadialL2→L[ℂ]RadialL2) (c : ℝ) (x : RadialL2) :
    A (c • x)=c • A x := ((A.restrictScalars ℝ).map_smul c x)


private theorem clock_transfer {h : ℝ} (hh : 0<h) (v : RadialL2) (g : ℝ → ℝ)
    (hv : (v : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (↑(base r*g r):ℂ)) :
    Represents h (exp (h*E) • U h v) (fun r => ∫ s,g s ∂neutralGroundKernel h r) := by
  have e : U h (exp (h*E) • U h v)=exp (h*E) • P h v := by
    rw [apply_real_smul,←ContinuousLinearMap.mul_apply,show U h*U h=P h from by
      rw [←neutral_friedrichs_heat_semigroup (half_pos hh) (half_pos hh),add_halves]]
  unfold Represents
  rw [e]
  filter_upwards [Lp.coeFn_smul (exp (h*E)) (P h v),interior_ae,
    neutral_friedrichs_kernel_action hh v] with r hs hr ha
  rw [hs,Pi.smul_apply,show P h v r=_ from ha,density_row h hr,
    integral_withDensity_eq_integral_toReal_smul (measurable_density_row h r)
      ((transition_density_ae h hr).mono fun s hw => hw ▸ ENNReal.ofReal_lt_top) _,
    ←integral_const_mul,←integral_complex_ofReal,←integral_smul]
  apply integral_congr_ae
  filter_upwards [interior_ae,transition_density_ae h hr,hv] with s hm hd hk
  have c : neutralFriedrichsKernel h r s = ((neutralFriedrichsKernel h r s).re:ℂ) :=
    Complex.ext rfl (neutral_friedrichs_kernel_nonnegative hh hr hm).2
  rw [hk,hd,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative hh hr hm),
    smul_eq_mul,c,Complex.real_smul,←Complex.ofReal_mul,←Complex.ofReal_mul]
  congr 1
  rw [base_eq hr,base_eq hm]
  unfold neutralGroundTransition E
  have ur := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
  field_simp [ur]

private theorem represents_bound {h : ℝ} (hh : 0<h) {x : RadialL2} {f : ℝ → ℝ}
    (hx : Represents h x f) : (∫ r,f r ∂ground)≤‖x‖ := by
  have eq : (∫ r,f r ∂ground)=(⟪neutralPreparedMode,U h x⟫).re := by
    unfold ground
    rw [prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
      prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,
      L2.inner_def,←RCLike.re_eq_complex_re,
      ←integral_re (L2.integrable_inner (𝕜:=ℂ) neutralPreparedMode _)]
    apply integral_congr_ae
    filter_upwards [neutral_prepared_mode_coe,hx] with r hv hu
    rw [preparedWeight,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,RCLike.inner_apply,
      hv,hu,Complex.conj_ofReal,←Complex.ofReal_mul,RCLike.re_eq_complex_re,Complex.ofReal_re]
    unfold base
    ring
  rw [eq]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [neutral_prepared_mode_unit,one_mul]
  nlinarith [heat_energy_bound hh x,mul_nonneg hh.le (sq_nonneg ‖B.adjoint (Q h x)‖),norm_nonneg x]


section GeneralWeight
variable (w : ℝ → ℝ → ℝ) (mw : ∀ h, Measurable (w h)) (cw : ∀ h r,w h r ≤ 1)
  (contract : ∀ {h : ℝ}, 0<h → ∀ x v : RadialL2,
    (∀ᵐ r ∂radialMeasure, ‖v r‖≤exp (w h r)*‖neutralFriedrichsHeat (h/2) x r‖) →
      ‖neutralFriedrichsHeat (h/2) v‖ ≤ ‖x‖)

private def weight (h r : ℝ) := exp (w h r)
include mw in
private theorem weight_measurable (h : ℝ) : Measurable (weight w h) := by
  exact (mw h).exp

include mw cw contract in
private theorem clock_lift {h : ℝ} (hh : 0<h) {x : RadialL2} {f : ℝ→ℝ} (hx : Represents h x f) :
    ∃ y : RadialL2, ‖y‖≤exp (h*E)*‖x‖ ∧
      Represents h y (fun r => ∫ s,weight w h s*f s ∂neutralGroundKernel h r) := by
  let a := fun r => (weight w h r : ℂ)
  have ma : Measurable a := Complex.measurable_ofReal.comp (weight_measurable w mw h)
  have cap : ∀ᵐ r ∂radialMeasure, ‖a r‖≤exp 1 := by
    apply ae_of_all
    intro r
    rw [show a r=(exp (w h r):ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.mpr (cw h _)
  have m : MemLp (fun r => a r*U h x r) 2 radialMeasure :=
    (Lp.memLp (U h x)).mul' (memLp_top_of_bound ma.aestronglyMeasurable _ cap)
  let v := m.toLp _
  have bv : (v : ℝ→ℂ) =ᵐ[radialMeasure] (fun r => a r*U h x r) := MemLp.coeFn_toLp m
  refine ⟨exp (h*E) • U h v,?_,clock_transfer hh v _ ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (exp_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
    apply contract hh
    filter_upwards [bv] with r hr
    rw [hr,norm_mul,show a r=(exp (w h r):ℂ) from rfl,
      Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  · filter_upwards [bv,hx] with r hr hr'
    rw [hr,hr',show a r=(weight w h r:ℂ) from rfl,←Complex.ofReal_mul]
    congr 1
    ring


open private start mstart step push step_integral from UV.NeutralTipRadialGrid

private def readout (h : ℝ) (n : ℕ) (f : ℝ→ℝ) (p : NeutralGrid) :=
  ENNReal.ofReal (exp (∑ i ∈ Finset.range n, w h (p i))*f (p 0))

include mw in
private theorem meas_readout (h : ℝ) (n : ℕ) {f : ℝ→ℝ} (mf : Measurable f) :
    Measurable (readout w h n f) := by
  unfold readout
  exact (Measurable.mul (Measurable.exp (Finset.measurable_fun_sum _ fun i _ => (mw h).comp
    (measurable_pi_apply i))) (mf.comp (measurable_pi_apply _))).ennreal_ofReal

include mw cw contract in
private theorem readout_bound {h : ℝ} (hh : 0<h) (n : ℕ) {x : RadialL2} {f : ℝ→ℝ}
    (hx : Represents h x f) (mf : Measurable f) (nf : ∀ r,0≤f r)
    {C : ℝ} (bf : ∀ r,f r≤C) :
    (∫⁻ p,readout w h n f p ∂neutralGridLaw h n) ≤ ENNReal.ofReal (exp (n*h*E)*‖x‖) := by
  induction n generalizing f x C with
  | zero =>
    change (∫⁻ p,readout w h 0 f p ∂ground.map start) ≤ _
    rw [lintegral_map (meas_readout w mw h _ mf) mstart]
    simp only [readout,Finset.range_zero,Finset.sum_empty,exp_zero,one_mul,start,Nat.cast_zero,zero_mul]
    have fi := Integrable.of_bound (μ:=ground) (f:=f) (C:=C) mf.aestronglyMeasurable
      (.of_forall fun r => by rw [Real.norm_of_nonneg (nf r)]; exact bf r)
    rw [←ofReal_integral_eq_lintegral_ofReal fi (.of_forall nf)]
    exact ENNReal.ofReal_le_ofReal (represents_bound hh hx)
  | succ n ih =>
    letI := neutral_ground_kernel_markov hh
    let g := fun s => weight w h s*f s
    let k := fun r => ∫ s,g s ∂neutralGroundKernel h r
    have mg : Measurable g := (weight_measurable w mw h).mul mf
    have ng (s) : 0≤g s := mul_nonneg (exp_nonneg _) (nf s)
    have bg (s) : g s ≤ exp 1*C := mul_le_mul (exp_le_exp.mpr (cw h _))
      (bf s) (nf s) (exp_nonneg _)
    have ig (r) : Integrable g (neutralGroundKernel h r) :=
      Integrable.of_bound (C:=exp 1*C) mg.aestronglyMeasurable
        (.of_forall fun s => by rw [Real.norm_of_nonneg (ng s)]; exact bg s)
    have mk : Measurable k := mg.stronglyMeasurable.integral_kernel.measurable
    have nk (r) : 0≤k r := integral_nonneg ng
    have bk (r) : k r ≤ exp 1*C := by
      simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
        integral_mono (ig r) (integrable_const _) bg
    obtain ⟨y,nb,hy⟩ := clock_lift w mw cw contract hh hx
    have recEq : (∫⁻ p,readout w h (n+1) f p ∂neutralGridLaw h (n+1)) =
        ∫⁻ p,readout w h n k p ∂neutralGridLaw h n := by
      rw [neutralGridLaw,Measure.lintegral_bind (step h).aemeasurable (meas_readout w mw h _ mf).aemeasurable]
      apply lintegral_congr
      intro p
      rw [step_integral hh p _ (meas_readout w mw h _ mf)]
      let a := exp (∑ i ∈ Finset.range n, w h (p i))
      have id' (s : ℝ) : readout w h (n+1) f (push (p,s))=ENNReal.ofReal a * ENNReal.ofReal (g s) := by
        rw [←ENNReal.ofReal_mul (exp_nonneg _),readout,Finset.sum_range_succ',exp_add,mul_assoc]
        rfl
      simp_rw [id']
      rw [lintegral_const_mul _ mg.ennreal_ofReal,
        ←ofReal_integral_eq_lintegral_ofReal (ig _) (.of_forall ng),←ENNReal.ofReal_mul (exp_nonneg _)]
      rfl
    rw [recEq]
    apply (ih hy mk nk bk).trans
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left nb (exp_nonneg _)).trans_eq ?_
    rw [←mul_assoc,←exp_add,Nat.cast_succ]
    ring_nf

include mw cw contract in
/-- A bounded increment whose sandwiched transfer is contractive has a
controlled exponential moment under the actual stationary grid. -/
theorem neutral_grid_weight_bound {h : ℝ} (hh : 0<h) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, w h (p i)))
      ∂neutralGridLaw h n) ≤ ENNReal.ofReal (Real.exp ((n*h+h/2)*neutralFrequency^2)) := by
  let x := exp (h/2*E) • neutralPreparedMode
  have e : U h x=neutralPreparedMode := by
    unfold x neutralPreparedMode U
    rw [apply_real_smul,apply_real_smul,neutral_ground_fixed_time (half_pos hh),smul_comm,
      smul_smul (exp (h/2*E)) (exp (-(h/2*E))),
      ←exp_add,add_neg_cancel,exp_zero,one_smul]
  have hx : Represents h x (fun _ => 1) := by
    unfold Represents
    rw [e]
    simpa only [base,mul_one] using neutral_prepared_mode_coe
  have nx : ‖x‖=exp (h/2*E) := by
    rw [show x=exp (h/2*E) • neutralPreparedMode from rfl,norm_smul,
      Real.norm_of_nonneg (exp_nonneg _),neutral_prepared_mode_unit,mul_one]
  have k := readout_bound w mw cw contract hh n hx measurable_const (fun _ => zero_le_one) (C:=1) (fun _ => le_rfl)
  rw [nx,←exp_add,←add_mul] at k
  simpa only [readout,mul_one] using k

end GeneralWeight

/-- The clock estimate uses the actual joint grid distribution, with
no independence or exponential integrability hypothesis. -/
theorem neutral_grid_exponential_bound {h : ℝ} (hh : 0<h) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, neutralClockStep h (p i)))
      ∂neutralGridLaw h n) ≤ ENNReal.ofReal (Real.exp ((n*h+h/2)*neutralFrequency^2)) := by
  exact neutral_grid_weight_bound neutralClockStep
    (fun h => by unfold neutralClockStep; fun_prop) (fun _ _ => min_le_left ..)
    (fun hh => neutral_clock_sandwich hh) hh n

end UV.OpticalPairVolume
