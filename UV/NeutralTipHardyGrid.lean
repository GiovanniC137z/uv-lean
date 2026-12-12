import UV.NeutralTipGridClock
import UV.NeutralTipRadialResolvent

/-! The exact Hardy tilt of the stationary quartic grid. A bounded
multiplication is first estimated on the physical smooth core. The
closed form graph then gives the same estimate on all energy vectors. -/

noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.OpticalCurrentCone UV.NeutralTipCharge
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology ContDiff
open private radialMultiplier radial_multiplier_pair multiplied_memLp from UV.NeutralTipRadialResolvent
open private extension_real_apply from UV.NeutralTipComplexTransfer
open private heat_factor heatSlope from UV.NeutralTipHeatKernel
open private heat_energy_bound riesz_sq weighted_contraction from UV.NeutralTipGridClock
private local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩

/-- The factor two is the neutral radial potential in the half-density chart. -/
def neutralHardyStep (h r : ℝ) := min (1/16:ℝ) (h*(2*(r^2)⁻¹))

private def V (h r : ℝ) := exp (neutralHardyStep h r)-1
private theorem mV (h : ℝ) : Measurable (V h) := by unfold V neutralHardyStep; fun_prop

private theorem nonneg {h : ℝ} (hh : 0<h) (r : ℝ) : 0≤neutralHardyStep h r := by
  unfold neutralHardyStep; positivity

private theorem cap {h : ℝ} (hh : 0<h) :
    ∀ᵐ r ∂radialMeasure, ‖V h r‖≤exp 1 := by
  apply ae_of_all
  intro r
  have a := one_le_exp (nonneg hh r)
  have b := exp_le_exp.mpr ((min_le_left ..).trans (by norm_num : (1:ℝ)/16 ≤ 1) :
    neutralHardyStep h r≤1)
  rw [V,Real.norm_of_nonneg (sub_nonneg.mpr a)]
  change exp (neutralHardyStep h r) ≤ exp 1 at b
  linarith

private theorem potential_bound {h r : ℝ} (hh : 0<h) (hr : 0<r) :
    V h r*r^2 ≤ (9/4:ℝ)*h := by
  let z := neutralHardyStep h r
  have zp : 0≤z := nonneg hh r
  have zu : z≤1/16 := min_le_left ..
  have a : exp z*(1-z)≤1 := (le_div_iff₀ (by linarith : 0<1-z)).mp
    (Real.exp_bound_div_one_sub_of_interval zp (by linarith))
  have b : exp z-1 ≤ 9/8*z := by
    nlinarith only [a,zu,zp,mul_nonneg (sub_nonneg.mpr (one_le_exp zp)) (sub_nonneg.mpr zu)]
  have c : z*r^2≤h*2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg r)).trans_eq ?_
    field_simp
  change (exp z-1)*r^2≤_
  linarith [mul_le_mul_of_nonneg_right b (sq_nonneg r)]

private theorem integral_data {h : ℝ} (hh : 0<h) (p : RealRadialL2) :
    Integrable (fun r => V h r*p r*p r) radialMeasure := by
  apply (L2.integrable_inner (𝕜:=ℝ) (radialMultiplier _ (mV h) (cap hh) p) p).congr
  filter_upwards [(multiplied_memLp _ (mV h) (cap hh) p).coeFn_toLp] with r hr
  rw [show radialMultiplier _ (mV h) (cap hh) p r=V h r*p r from hr,RCLike.inner_apply,conj_trivial]
  ring

private theorem real_energy_bound {h : ℝ} (hh : 0<h) (f : RealRadialL2) :
    (∫ r,V h r*neutralVolterra f r*neutralVolterra f r ∂radialMeasure)≤h*‖f‖^2 := by
  let A := radialMultiplier _ (mV h) (cap hh)
  let S := {p : RealRadialL2 × RealRadialL2 | ⟪A p.1,p.1⟫_ℝ ≤ h*‖p.2‖^2}
  have cl : IsClosed S := isClosed_le ((A.continuous.comp continuous_fst).inner continuous_fst)
    (by fun_prop)
  rw [←radial_multiplier_pair _ (mV h) (cap hh)]
  change (neutralVolterra f,f)∈S
  have g : (neutralVolterra f,f)∈range (fun w : RealRadialL2 => (neutralVolterra w,w)) := ⟨f,rfl⟩
  rw [←neutral_friedrichs_form_graph] at g
  refine closure_minimal ?_ cl g
  rintro _ ⟨ψ,c,s,rfl⟩
  let cp := (continuous_id.pow 2).mul c.continuous
  let p := regularRadial (fun r => r^2*ψ r) cp
  change ⟪A p,p⟫_ℝ ≤ h*‖neutralEnergyCoordinate ψ c‖^2
  rw [radial_multiplier_pair,neutral_energy_coordinate_norm]
  have wall : ψ 1=0 := image_eq_zero_of_notMem_tsupport (fun k => lt_irrefl _ (s k).2)
  have hard := UV.NeutralTipMaxwell.quartic_radial_hardy
    (fun r => (c.differentiable (by simp) r).hasDerivAt)
    ((contDiff_infty_iff_deriv.mp c).2.continuous) wall
  simp only [intervalIntegral.integral_of_le zero_le_one,Real.norm_eq_abs,sq_abs] at hard
  have ci : Integrable (fun r => 9/4*h*(r^2*ψ r^2)) radialMeasure :=
    (show Continuous (fun r : ℝ => 9/4*h*(r^2*ψ r^2)) from
      continuous_const.mul ((continuous_id.pow 2).mul (c.continuous.pow 2))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  refine (integral_mono_ae (integral_data hh p) ci ?_).trans ?_
  · filter_upwards [regularRadial_coe (fun r => r^2*ψ r) cp,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with r hr he
    rw [show p r=r^2*ψ r from hr]
    linarith only [mul_le_mul_of_nonneg_right (potential_bound hh he.1)
      (show 0≤r^2*ψ r^2 by positivity)]

  · rw [integral_const_mul]
    unfold radialMeasure
    linarith [mul_le_mul_of_nonneg_left hard hh.le]

private theorem norm_decompose (f : RadialL2) :
    ‖f‖^2=‖radialRealPart f‖^2+‖radialImagPart f‖^2 := by
  have e (v : RealRadialL2) : ‖radialComplexLift v‖^2=‖v‖^2 := by
    rw [←riesz_sq,radial_complex_inner,Complex.ofReal_re,real_inner_self_eq_norm_sq]
  conv_lhs => rw [←radial_complex_decompose f]
  rw [norm_add_sq (𝕜:=ℂ),norm_smul,Complex.norm_I,one_mul,inner_smul_right,radial_complex_inner,
    RCLike.re_eq_complex_re,Complex.I_mul_re,Complex.ofReal_im,neg_zero,mul_zero,add_zero,e,e]

private abbrev B := complexNeutralVolterra
private abbrev U (h : ℝ) := neutralFriedrichsHeat (h/2)

private theorem potential_energy {h : ℝ} (hh : 0<h) (f : RadialL2) :
    Integrable (fun r => V h r * ‖B f r‖^2) radialMeasure ∧
      (∫ r,V h r * ‖B f r‖^2 ∂radialMeasure)≤h*‖f‖^2 := by
  let a := neutralVolterra (radialRealPart f)
  let b := neutralVolterra (radialImagPart f)
  let x := radialComplexLift a
  let y := radialComplexLift b
  have e : B f=x+Complex.I • y := extension_real_apply neutralVolterra f
  have eq : (fun r => V h r*a r*a r+V h r*b r*b r) =ᵐ[radialMeasure]
      (fun r => V h r*‖B f r‖^2) := by
    filter_upwards [Lp.coeFn_add x (Complex.I • y),Lp.coeFn_smul Complex.I y,
      Complex.ofRealCLM.coeFn_compLpL a,Complex.ofRealCLM.coeFn_compLpL b] with r h1 h2 h3 h4
    rw [e,h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,show x r=(a r:ℂ) from h3,
      show y r=(b r:ℂ) from h4,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,add_zero,zero_add]
    ring
  have ia := integral_data hh a
  have ib := integral_data hh b
  refine ⟨(ia.add ib).congr eq,?_⟩
  rw [←integral_congr_ae eq,integral_add ia ib,norm_decompose f,mul_add]
  exact add_le_add (real_energy_bound hh _) (real_energy_bound hh _)

private def weighted (h : ℝ) (x : RadialL2) (r : ℝ) :=
  exp (neutralHardyStep h r)*‖U h x r‖^2

private theorem hardy_budget {h : ℝ} (hh : 0<h) (x : RadialL2) :
    Integrable (weighted h x) radialMeasure ∧
    (∫ r,weighted h x r ∂radialMeasure) ≤ ‖x‖^2 ∧
    ∀ᵐ r ∂radialMeasure,exp (neutralHardyStep h r)*‖U h x r‖^2 ≤ weighted h x r := by
  let f := B.adjoint (heatSlope (h/2) x)
  have e : U h x=B f := congrArg (fun A : RadialL2→L[ℂ]RadialL2 => A x) (heat_factor _)
  have a := L2.integrable_inner (𝕜:=ℂ) (U h x) (U h x)
  have i : Integrable (fun r => ‖U h x r‖^2) radialMeasure := by
    simp_rw [←riesz_sq]
    exact a.re
  have norm_eq : (∫ r,‖U h x r‖^2 ∂radialMeasure)=‖U h x‖^2 := by
    rw [←riesz_sq,L2.inner_def,←RCLike.re_eq_complex_re,←integral_re a]
    exact integral_congr_ae (.of_forall fun _ => (riesz_sq _).symm)
  obtain ⟨j,b⟩ := potential_energy hh f
  have eq : weighted h x = fun r => ‖U h x r‖^2 + V h r*‖B f r‖^2 := by
    funext r
    unfold weighted V
    rw [e]
    ring
  refine ⟨eq.symm ▸ i.add j,?_,.of_forall fun _ => le_rfl⟩
  rw [eq,integral_add i j,norm_eq]
  exact (add_le_add le_rfl b).trans (heat_energy_bound hh x)

/-- Actual exponential occupation estimate at the neutral inverse-square
coupling. In each step the loss in kinetic energy absorbs the bounded
multiplication through the sharp 4/9 Hardy inequality. -/
theorem neutral_grid_hardy_bound {h : ℝ} (hh : 0<h) (n : ℕ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, neutralHardyStep h (p i)))
      ∂neutralGridLaw h n) ≤ ENNReal.ofReal (Real.exp ((n*h+h/2)*neutralFrequency^2)) := by
  apply neutral_grid_weight_bound neutralHardyStep (fun h => by unfold neutralHardyStep; fun_prop)
    (fun _ _ => (min_le_left ..).trans (by norm_num : (1:ℝ)/16≤1)) _ hh n
  exact fun ht => weighted_contraction _ _ (hardy_budget ht)

end UV.OpticalPairVolume
