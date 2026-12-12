import UV.NeutralFinishLimit
import UV.ContinueSeamClockLimit

/-! The endpoint test and the Euler factor are evaluated on the exact
stationary finite-dimensional distributions of the quartic preparation. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.OpticalCurrentCone UV.NeutralTipCharge UV.NeutralTipPair
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private clock_transfer apply_real_smul weight weight_measurable Represents from UV.NeutralTipGridClock
open private prepared_weight_measure prepared_weight_measurable preparedWeight from UV.NeutralTipGroundKernel
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev P := neutralFriedrichsHeat
private abbrev u := neutralPreparedMode
private abbrev E := neutralFrequency^2
private abbrev base (r : ℝ) := r^2*neutralProfile r
private abbrev ground := quarticRadiusLaw neutralChargeDensity
private local instance : IsProbabilityMeasure ground := neutral_density_data.1

variable (w : ℝ→ℝ→ℝ) (mw : ∀ h,Measurable (w h))
  (H : ℝ→ℝ) (mH : Measurable H) {D : ℝ} (bH : ∀ r,H r ∈ Icc 0 D)

open private start mstart step push step_integral from UV.NeutralTipRadialGrid

private def readout (h : ℝ) (n : ℕ) (f : ℝ→ℝ) (p : NeutralGrid) :=
  ENNReal.ofReal (H (p n)*exp (∑ i ∈ Finset.range n, w h (p i))*f (p 0))

include mw mH in
private theorem meas_readout (h : ℝ) (n : ℕ) {f : ℝ→ℝ} (mf : Measurable f) :
    Measurable (readout w H h n f) := by
  unfold readout
  exact (Measurable.mul ((mH.comp (measurable_pi_apply _)).mul (Measurable.exp (Finset.measurable_fun_sum _ fun i _ => (mw h).comp
    (measurable_pi_apply i)))) (mf.comp (measurable_pi_apply _))).ennreal_ofReal

include mw mH bH in
private theorem readout_pair {h : ℝ} (hh : 0<h) (cw : ∀ r,w h r≤1)
    (W : Op) (rep : ∀ v : RadialL2, ∀ᵐ r ∂radialMeasure,W v r=(exp (w h r):ℂ)*v r)
    (v : RadialL2) (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (n : ℕ) {x : RadialL2} {f : ℝ→ℝ}
    (hx : ∀ᵐ r ∂radialMeasure,(exp (h*E) • P h x) r=((base r*f r:ℝ):ℂ)) (mf : Measurable f) (nf : ∀ r,0≤f r)
    {C : ℝ} (bf : ∀ r,f r≤C) :
    (↑(∫⁻ p,readout w H h n f p ∂neutralGridLaw h n).toReal:ℂ) =
      (exp (n*h*E):ℂ)*⟪v,exp (h*E) • P h (((W*P h)^n) x)⟫ := by
  induction n generalizing f x C with
  | zero =>
    change (↑(∫⁻ p,readout w H h 0 f p ∂ground.map start).toReal:ℂ) = _
    rw [lintegral_map (meas_readout w mw H mH h _ mf) mstart]
    simp only [readout,Finset.range_zero,Finset.sum_empty,exp_zero,mul_one,start,Nat.cast_zero,zero_mul,Complex.ofReal_one,one_mul,pow_zero,ContinuousLinearMap.one_apply]
    have nn (r) := mul_nonneg (bH r).1 (nf r)
    have fi := Integrable.of_bound (μ:=ground) (f:=fun r => H r*f r) (C:=D*C)
      (mH.mul mf).aestronglyMeasurable (.of_forall fun r => by
        rw [Real.norm_of_nonneg (nn r)]
        exact mul_le_mul (bH r).2 (bf r) (nf r) ((bH r).1.trans (bH r).2))
    rw [←ofReal_integral_eq_lintegral_ofReal fi (.of_forall nn),ENNReal.toReal_ofReal (integral_nonneg nn)]
    unfold ground
    rw [prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
      prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,←integral_complex_ofReal,
      L2.inner_def]
    apply integral_congr_ae
    filter_upwards [neutral_prepared_mode_coe,hv,hx] with r hu hv' hx'
    rw [preparedWeight,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,RCLike.inner_apply,
      hv',hx',hu,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
    unfold base
    push_cast
    ring
  | succ n ih =>
    letI := neutral_ground_kernel_markov hh
    let g := fun s => weight w h s*f s
    let k := fun r => ∫ s,g s ∂neutralGroundKernel h r
    have mg : Measurable g := (weight_measurable w mw h).mul mf
    have ng (s) : 0≤g s := mul_nonneg (exp_nonneg _) (nf s)
    have bg (s) : g s ≤ exp 1*C := mul_le_mul (exp_le_exp.mpr (cw _))
      (bf s) (nf s) (exp_nonneg _)
    have ig (r) : Integrable g (neutralGroundKernel h r) :=
      Integrable.of_bound (C:=exp 1*C) mg.aestronglyMeasurable
        (.of_forall fun s => by rw [Real.norm_of_nonneg (ng s)]; exact bg s)
    have mk : Measurable k := mg.stronglyMeasurable.integral_kernel.measurable
    have nk (r) : 0≤k r := integral_nonneg ng
    have bk (r) : k r ≤ exp 1*C := by
      simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using
        integral_mono (ig r) (integrable_const _) bg
    let y := W (exp (h*E) • P h x)
    have hy : ∀ᵐ r ∂radialMeasure,(exp (h*E) • P h y) r=((base r*k r:ℝ):ℂ) := by
      have yy : (y:ℝ→ℂ) =ᵐ[radialMeasure] fun r => ((base r*g r:ℝ):ℂ) := by
        filter_upwards [rep (exp (h*E) • P h x),hx] with r e e'
        rw [show y r=_ from e,e',←Complex.ofReal_mul]
        unfold g weight
        congr 1
        ring
      have eqn := clock_transfer hh y g yy
      unfold Represents at eqn
      change (↑(P (h/2) (exp (h*E) • P (h/2) y)) : ℝ → ℂ) =ᵐ[radialMeasure] _ at eqn
      rw [apply_real_smul,←ContinuousLinearMap.mul_apply,show P (h/2)*P (h/2)=P h from by
        rw [←neutral_friedrichs_heat_semigroup (half_pos hh) (half_pos hh),add_halves]] at eqn
      exact eqn
    have recEq : (∫⁻ p,readout w H h (n+1) f p ∂neutralGridLaw h (n+1)) =
        ∫⁻ p,readout w H h n k p ∂neutralGridLaw h n := by
      rw [neutralGridLaw,Measure.lintegral_bind (step h).aemeasurable (meas_readout w mw H mH h _ mf).aemeasurable]
      apply lintegral_congr
      intro p
      rw [step_integral hh p _ (meas_readout w mw H mH h _ mf)]
      let a := H (p n)*exp (∑ i ∈ Finset.range n, w h (p i))
      have na := mul_nonneg (bH (p n)).1 (exp_nonneg (∑ i ∈ Finset.range n, w h (p i)))
      have id' (s : ℝ) : readout w H h (n+1) f (push (p,s))=ENNReal.ofReal a * ENNReal.ofReal (g s) := by
        rw [←ENNReal.ofReal_mul na,readout,Finset.sum_range_succ',exp_add,←mul_assoc,mul_assoc (H _ * _) (exp _) (f _)]
        rfl
      simp_rw [id']
      rw [lintegral_const_mul _ mg.ennreal_ofReal,
        ←ofReal_integral_eq_lintegral_ofReal (ig _) (.of_forall ng),←ENNReal.ofReal_mul na]
      rfl
    rw [recEq]
    rw [ih hy mk nk bk]
    unfold y
    rw [apply_real_smul,apply_real_smul,apply_real_smul]
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,←mul_assoc]
    erw [←Complex.ofReal_mul,
      ←exp_add,Nat.cast_succ,pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    rw [show (n:ℝ)*h*E+h*E=(↑n+1)*h*E by ring]


end UV.OpticalPairVolume
