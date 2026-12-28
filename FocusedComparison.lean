import UV.NeutralTipCellCoulombForm
import UV.NeutralTipHeatIncrement
import UV.NeutralTipContinuousPath
import UV.ContinueSeamClockLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import UV.MovingIntervalFourier
import UV.ContinueOrderedTorusPhoton
import UV.ContinueOrderedTorusGaussian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The heat step pays for the full form energy of its output, including the inverse spectrum at zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamResummed.heat_diff UV.SeamResummed.slope_cont from UV.NeutralTipSlabVariation

abbrev Operator := RadialL2 →L[ℂ] RadialL2
def slope (t : ℝ) := dslope (inverseHeat t) 0
def generatorStep (t : ℝ) : Operator := cfc (slope t) complexNeutralGreen

theorem slope_continuous (t : ℝ) : Continuous (slope t) :=
  UV.SeamResummed.slope_cont (UV.SeamResummed.heat_diff t) 0

theorem step_identity (t x : ℝ) : x*slope t x=inverseHeat t x := by
  simpa only [sub_zero,inverseHeat,zero_div,expNegInvGlue.zero,smul_eq_mul,slope] using
    sub_smul_dslope (inverseHeat t) 0 x

def budget (t x : ℝ) :=
  inverseHeat t x*inverseHeat t x+2*t*(slope t x*inverseHeat t x)

theorem budget_one {t x : ℝ} (ht : 0<t) (hx : 0≤x) : ‖budget t x‖≤1 := by
  rcases hx.eq_or_lt with rfl|p
  · simp [budget,inverseHeat,expNegInvGlue.zero]
  let a := t/x
  have ha : 0<a := div_pos ht p
  have e : budget t x=(2*a+1)*exp (-(2*a)) := by
    have h : slope t x=inverseHeat t x/x := (eq_div_iff p.ne').mpr
      ((mul_comm ..).trans (step_identity _ _))
    rw [budget,h,inverseHeat_positive_energy p ht,neg_div,show -(2*a)= -a + -a by ring,exp_add]
    dsimp only [a]
    ring
  rw [e,Real.norm_of_nonneg (by positivity),exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  exact Real.add_one_le_exp _

def heatBudget (t : ℝ) : Operator :=
  neutralFriedrichsHeat t * neutralFriedrichsHeat t +
    (2*t) • (generatorStep t * neutralFriedrichsHeat t)

theorem budget_norm {t : ℝ} (ht : 0<t) : ‖heatBudget t‖≤1 := by
  let G := complexNeutralGreen
  let v := inverseHeat t
  let w := slope t
  have a : Continuous v := (UV.SeamResummed.heat_diff t).continuous
  have b : Continuous w := slope_continuous t
  have h : cfc (budget t) G=heatBudget t := by
    unfold budget
    rw [cfc_add G (fun x => v x*v x) (fun x => 2*t*(w x*v x)) (a.mul a).continuousOn
      (continuous_const.mul (b.mul a)).continuousOn,
      cfc_const_mul (2*t) (fun x => w x*v x) G (b.mul a).continuousOn,
      cfc_mul v v G a.continuousOn a.continuousOn,
      cfc_mul w v G b.continuousOn a.continuousOn]
    rfl
  rw [←h]
  apply norm_cfc_le zero_le_one
  intro x hx
  exact budget_one ht (spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx)

end UV.OpticalMoment

end

/-! Half-density energy coordinate for the exact killed neutral transfer in the quartic normal variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.heat_factor from UV.NeutralTipHeatKernel
def energyVec (t : ℝ) (f : RadialL2) : RadialL2 :=
  complexNeutralVolterra.adjoint (generatorStep t f)

theorem recover (t : ℝ) (f : RadialL2) :
    complexNeutralVolterra (energyVec t f)=neutralFriedrichsHeat t f := by
  rw [UV.OpticalPairVolume.heat_factor]
  rfl

theorem step_tip (t : ℝ) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,‖neutralFriedrichsHeat t f r‖≤2*sqrt r*‖energyVec t f‖ := by
  rw [←recover]
  exact complex_neutral_volterra_tip_bound _

theorem adjoint_pair (P : Operator) (hP : IsSelfAdjoint P) (f g : RadialL2) :
    ⟪f,P g⟫=⟪P f,g⟫ := by
  rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,hP.star_eq]

theorem scalar_energy (t : ℝ) (f : RadialL2) :
    ⟪f,generatorStep t (neutralFriedrichsHeat t f)⟫=⟪energyVec t f,energyVec t f⟫ := by
  have h : IsSelfAdjoint (generatorStep t) := cfc_predicate _ _
  rw [adjoint_pair _ h,←recover,←ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem energy_law {t : ℝ} (ht : 0<t) (f : RadialL2) :
    ‖neutralFriedrichsHeat t f‖^2+2*t*‖energyVec t f‖^2 ≤ ‖f‖^2 := by
  have h : (⟪f,heatBudget t f⟫).re=‖neutralFriedrichsHeat t f‖^2+2*t*‖energyVec t f‖^2 := by
    change (⟪f,neutralFriedrichsHeat t (neutralFriedrichsHeat t f)+
      ((2*t:ℝ):ℂ) • generatorStep t (neutralFriedrichsHeat t f)⟫).re=_
    rw [inner_add_right,inner_smul_right,scalar_energy,
      adjoint_pair _ (neutral_friedrichs_heat_selfAdjoint t),Complex.add_re,Complex.re_ofReal_mul]
    simp only [←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner]
  have b := (heatBudget t).le_of_opNorm_le (budget_norm ht) f
  rw [←h,sq]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (by simpa using b) (norm_nonneg _)))

end UV.OpticalMoment

end

/-! A general nonnegative radial potential. Integrability against r dr makes its tip contribution arbitrarily small in the energy norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

structure Cost where
  V : ℝ→ℝ
  measurable : Measurable V
  nn : ∀ r,0≤V r
  cont : ContinuousOn V (Ioi 0)
  small : Integrable (fun r => r*V r) radialMeasure

variable (P : Cost)

def tail (K r : ℝ) := r*max (P.V r-K) 0
theorem radial_in : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

theorem tail_int {K : ℝ} (p : 0≤K) : Integrable (tail P K) radialMeasure := by
  refine P.small.mono' ((measurable_id.mul
    ((P.measurable.sub measurable_const).max measurable_const)).aestronglyMeasurable) ?_
  filter_upwards [radial_in] with r hr
  rw [tail,Real.norm_of_nonneg (mul_nonneg hr.1.le (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ p) (P.nn _)) hr.1.le

theorem cut_tail : ∃ K : ℝ,0≤K ∧ 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1 := by
  have h : Tendsto (fun n : ℕ => ∫ r,tail P n r ∂radialMeasure) atTop
      (𝓝 (∫ _ : ℝ,(0:ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun r => r*P.V r)
    · exact fun n => (tail_int P (Nat.cast_nonneg n)).aestronglyMeasurable
    · exact P.small
    · intro n
      filter_upwards [radial_in] with r hr
      rw [tail,Real.norm_of_nonneg (mul_nonneg hr.1.le (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (Nat.cast_nonneg _)) (P.nn _)) hr.1.le
    · apply ae_of_all
      intro r
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.V r))] with n hn
      rw [tail,max_eq_right (sub_nonpos.mpr hn),mul_zero]
  rw [integral_zero] at h
  obtain ⟨n,hn⟩ := ((h.const_mul (4*exp 1)).eventually
    (gt_mem_nhds (show 4*exp 1*0<1 by simp))).exists
  exact ⟨n,Nat.cast_nonneg _,le_of_lt hn⟩

def clipped (N : ℕ) (r : ℝ) := min (P.V r) (N:ℝ)
theorem clip_m (N : ℕ) : Measurable (clipped P N) := P.measurable.min measurable_const
theorem clip_nn (N : ℕ) (r : ℝ) : 0≤clipped P N r := le_min (P.nn _) (by positivity)

theorem exp_step {t x : ℝ} (ht : 0<t) (px : 0≤x) (h : 2*t*x≤1) :
    exp (t*x)^2 ≤ 1+2*t*x*exp 1 := by
  let y := 2*t*x
  have p : 0≤y := by unfold y; positivity
  have e : exp (-y)*exp y=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (exp_pos y).le
  have b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) p
  rw [sq,←exp_add,show t*x+t*x=y by unfold y;ring]
  change exp y ≤ 1+y*exp 1
  change y*exp y≤_ at b
  linarith only [a,e,b]

end UV.OpticalMoment

end

/-! The clipped left-endpoint tilt has an operator norm bound uniform in the clipping level once the time step is fine enough. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {t K : ℝ} (P : Cost) {N : ℕ}
def squareWeight (t : ℝ) (N : ℕ) (f : RadialL2) (r : ℝ) :=
  exp (t*clipped P N r)^2 * ‖neutralFriedrichsHeat t f r‖^2

theorem step_dom (ht : 0<t) (h : 2*t*N≤1) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,squareWeight P t N f r ≤
      (1+2*t*exp 1*K)*‖neutralFriedrichsHeat t f r‖^2 +
      8*t*exp 1*‖energyVec t f‖^2 * tail P K r := by
  filter_upwards [step_tip t f,radial_in] with r hr p
  let a := max (P.V r-K) 0
  have b : 0≤a := le_max_right _ _
  have c : clipped P N r ≤ K+a := (min_le_left _ _).trans (by
    have hq : P.V r-K≤a := le_max_left _ _
    linarith only [hq])
  let z := ‖neutralFriedrichsHeat t f r‖^2
  have z0 : 0≤z := sq_nonneg _
  have u : z ≤ 4*r*‖energyVec t f‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq ?_
    rw [mul_pow,mul_pow,sq_sqrt p.1.le]
    ring
  have v := exp_step ht (clip_nn P N r)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h)
  calc
    _ ≤ (1+2*t*exp 1*(K+a))*z := mul_le_mul_of_nonneg_right (v.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left c (show 0≤2*t*exp 1 by positivity)])) z0
    _ = (1+2*t*exp 1*K)*z+2*t*exp 1*a*z := by ring
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left u
      (show 0≤2*t*exp 1*a by positivity)).trans_eq (by dsimp [tail,a];ring))

theorem half_norm (f : RadialL2) :
    (∫ r,‖f r‖^2 ∂radialMeasure)=‖f‖^2 := by
  have hi := L2.integrable_inner (𝕜:=ℂ) f f
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) f f)
  rw [←integral_re hi] at e
  simpa only [←norm_sq_eq_re_inner] using e.symm

theorem pay_step (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (f : RadialL2) :
    (∫ r,squareWeight P t N f r ∂radialMeasure) ≤ exp (t*(exp 1*K))^2*‖f‖^2 := by
  have i := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (neutralFriedrichsHeat t f)).aestronglyMeasurable).mp (Lp.memLp _)
  let A := 1+2*t*exp 1*K
  let B := 8*t*exp 1*‖energyVec t f‖^2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((i.const_mul A).add ((tail_int P hK).const_mul B)) (step_dom P ht h f)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul A) ((tail_int P hK).const_mul B),
    integral_const_mul,integral_const_mul,half_norm]
  have a : 1≤A := le_add_of_nonneg_right (by positivity)
  have b : A≤exp (t*(exp 1*K))^2 := by
    rw [sq,←exp_add]
    apply le_trans _ (Real.add_one_le_exp _)
    exact le_of_eq (by unfold A;ring)
  have c : B*(∫ r,tail P K r ∂radialMeasure) ≤ A*(2*t*‖energyVec t f‖^2) := by
    have p := mul_le_mul_of_nonneg_right (cut.trans a)
      (show 0≤2*t*‖energyVec t f‖^2 by positivity)
    dsimp only [B]
    linarith only [p]
  exact (add_le_add le_rfl c).trans ((le_of_eq (mul_add ..).symm).trans
    (mul_le_mul b (energy_law ht f) (by positivity) (by positivity)))

end UV.OpticalMoment

end

/-! Ground conjugation of arbitrary bounded nonnegative endpoint observables. The wave lives in dr and its squared norm is the prepared L² cost. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

abbrev law := quarticRadiusLaw neutralChargeDensity
local instance lawProb : IsProbabilityMeasure law := neutral_density_data.1
def baseScale := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
abbrev mode := neutralEigenfunction neutralFrequency
abbrev energy := neutralFrequency^2
def unitWave (r : ℝ) := r^2*neutralProfile r

theorem wave_read {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r=mode r/baseScale := by
  unfold unitWave neutralProfile baseScale regularProfile mode
  rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.1.ne')]

theorem wave_m : Measurable unitWave :=
  (measurable_id.pow_const _).mul neutral_profile_normalized.1

theorem wave_integral (f : ℝ→ℝ) :
    (∫ r,f r ∂law)=∫ r,unitWave r^2*f r ∂radialMeasure := by
  unfold law
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change (ENNReal.ofReal (r^4*neutralProfile r^2)).toReal*f r=(r^2*neutralProfile r)^2*f r
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring

structure Test where
  f : ℝ→ℝ
  m : Measurable f
  nn : ∀ r,0≤f r
  bound : ∃ C : ℝ,∀ r,f r≤C

def wave (F : Test) (r : ℝ) : ℂ := ((unitWave r*F.f r:ℝ):ℂ)

theorem wave_mem (F : Test) : MemLp (wave F) 2 radialMeasure := by
  obtain ⟨C,h⟩ := F.bound
  apply ((Lp.memLp neutralPreparedMode).norm.const_mul C).mono'
    (Complex.measurable_ofReal.comp (wave_m.mul F.m)).aestronglyMeasurable
  filter_upwards [neutral_prepared_mode_coe] with r hr
  change ‖wave F r‖ ≤ C*‖neutralPreparedMode r‖
  rw [wave,Complex.norm_real,norm_mul,Real.norm_of_nonneg (F.nn r),hr,
    Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right (h r) (norm_nonneg (unitWave r))

def vec (F : Test) := (wave_mem F).toLp (wave F)
theorem vec_coe (F : Test) : (vec F:ℝ→ℂ) =ᵐ[radialMeasure] wave F :=
  (wave_mem F).coeFn_toLp

theorem vec_sq (F : Test) : ‖vec F‖^2=∫ r,F.f r^2 ∂law := by
  rw [←half_norm,wave_integral]
  apply integral_congr_ae
  filter_upwards [vec_coe F] with r h
  rw [h,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

end UV.OpticalMoment

end

/-! Relate the bounded Markov iteration to the actual half-density semigroup, retaining the free ground energy. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
open private UV.OpticalPairVolume.heat_kernel_integrable_mul
  UV.OpticalPairVolume.density_row UV.OpticalPairVolume.measurable_density_row
  UV.OpticalPairVolume.transition_density_ae from UV.NeutralTipGroundKernel
variable {t : ℝ}

def evolve (t : ℝ) (F : Test) (r : ℝ) := ∫ s,F.f s ∂neutralGroundKernel t r

theorem test_integrable (F : Test) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable F.f μ := by
  obtain ⟨C,h⟩ := F.bound
  apply Integrable.of_bound F.m.aestronglyMeasurable C
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (F.nn x)).trans_le (h x)

theorem evolve_meas (t : ℝ) (F : Test) : Measurable (evolve t F) := by
  have a : evolve t F=fun r =>
      (∫⁻ s,ENNReal.ofReal (F.f s) ∂neutralGroundKernel t r).toReal := by
    funext r
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall F.nn) F.m.aestronglyMeasurable
  rw [a]
  exact F.m.ennreal_ofReal.lintegral_kernel.ennreal_toReal

theorem evolve_pos (t : ℝ) (F : Test) (r : ℝ) : 0≤evolve t F r := integral_nonneg F.nn
theorem evolve_bound (ht : 0<t) (F : Test) {C : ℝ} (b : ∀ r,F.f r≤C) (r : ℝ) :
    evolve t F r ≤ C := by
  letI := neutral_ground_kernel_markov ht
  letI := (neutral_ground_kernel_markov ht).isProbabilityMeasure r
  exact (integral_mono (test_integrable F (neutralGroundKernel t r)) (integrable_const C) b).trans_eq
    (by simp)

theorem heat_read (ht : 0<t) (F : Test) :
    ∀ᵐ r ∂radialMeasure,
      (neutralFriedrichsHeat t (vec F) r).re =
        ∫ s,(neutralFriedrichsKernel t r s).re*(unitWave s*F.f s) ∂radialMeasure := by
  filter_upwards [neutral_friedrichs_kernel_action ht (vec F)] with r hr
  rw [hr,←RCLike.re_eq_complex_re,
    ←integral_re (UV.OpticalPairVolume.heat_kernel_integrable_mul t r (vec F))]
  apply integral_congr_ae
  filter_upwards [vec_coe F] with s hv
  rw [hv,wave,RCLike.re_eq_complex_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem heat_conjugate (ht : 0<t) (F : Test) :
    ∀ᵐ r ∂radialMeasure,unitWave r*evolve t F r =
      exp (t*energy)*(neutralFriedrichsHeat t (vec F) r).re := by
  filter_upwards [radial_in,heat_read ht F] with r hr h
  rw [h,evolve,UV.OpticalPairVolume.density_row t hr,
    integral_withDensity_eq_integral_toReal_smul (UV.OpticalPairVolume.measurable_density_row t r)
      ((UV.OpticalPairVolume.transition_density_ae t hr).mono fun s hs=>hs ▸ ENNReal.ofReal_lt_top) _,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.transition_density_ae t hr,radial_in] with s hw hs
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul,
    wave_read hr,wave_read hs]
  have p : 0<mode r := neutral_first_regular_mode.2.2.2.1 r hr
  change (mode r/baseScale)*(exp (t*energy)*(neutralFriedrichsKernel t r s).re*
    mode s/mode r*F.f s)=exp (t*energy)*((neutralFriedrichsKernel t r s).re*(mode s/baseScale*F.f s))
  by_cases e : baseScale=0
  · simp [e]
  field_simp

end UV.OpticalMoment

end

/-! One clipped multiplication followed by one Markov transition. The rate depends on the radial potential alone. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {t K : ℝ} (P : Cost) {N : ℕ}

def node (N : ℕ) (t r : ℝ) := exp (t*clipped P N r)

def tilted (N : ℕ) (ht : 0<t) (F : Test) : Test where
  f r := node P N t r * evolve t F r
  m := ((measurable_const.mul (clip_m P N)).exp).mul (evolve_meas t F)
  nn r := mul_nonneg (exp_nonneg _) (evolve_pos ..)
  bound := by
    obtain ⟨C,b⟩ := F.bound
    refine ⟨exp (t*N)*C,fun r => ?_⟩
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le))
      (evolve_bound ht F b r) (evolve_pos ..) (exp_nonneg _)

theorem square_int (F : Test) : Integrable (fun r => unitWave r^2 * F.f r^2) radialMeasure := by
  have i := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (vec F)).aestronglyMeasurable).mp (Lp.memLp _)
  apply i.congr
  filter_upwards [vec_coe F] with r hr
  rw [hr,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

theorem compare_step (ht : 0<t) (N : ℕ) (F : Test) :
    ‖vec (tilted P N ht F)‖^2 ≤
      exp (t*energy)^2*(∫ r,squareWeight P t N (vec F) r ∂radialMeasure) := by
  have m : Measurable (squareWeight P t N (vec F)) :=
    (((measurable_const.mul (clip_m P N)).exp).pow_const 2).mul
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const _)
  have i : Integrable (squareWeight P t N (vec F)) radialMeasure := by
    have j := (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable (neutralFriedrichsHeat t (vec F))).aestronglyMeasurable).mp (Lp.memLp _)
    apply (j.const_mul (exp (t*N)^2)).mono' m.aestronglyMeasurable
    exact ae_of_all _ fun r => by
      rw [squareWeight,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le)) _) (sq_nonneg _)
  rw [vec_sq,wave_integral,←integral_const_mul]
  apply integral_mono_ae (square_int _) (i.const_mul _)
  filter_upwards [heat_conjugate ht F] with r h
  let z := neutralFriedrichsHeat t (vec F) r
  have k : z.re^2≤‖z‖^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  change unitWave r^2 * (node P N t r * evolve t F r)^2 ≤
    exp (t*energy)^2 * (node P N t r ^ 2 * ‖z‖^2)
  calc
    _ = node P N t r ^ 2 * (unitWave r*evolve t F r)^2 := by ring
    _ = exp (t*energy)^2 * (node P N t r^2 * z.re^2) := by rw [h];dsimp [z];ring
    _ ≤ _ := by gcongr

def rate (K : ℝ) := energy+exp 1*K

theorem tilted_norm (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (F : Test) :
    ‖vec (tilted P N ht F)‖ ≤ exp (t*rate K)*‖vec F‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (compare_step P ht N F).trans
  refine (mul_le_mul_of_nonneg_left (pay_step P hK cut ht h _) (sq_nonneg _)).trans_eq ?_
  rw [rate,mul_add,exp_add,mul_pow,mul_pow,mul_assoc]

end UV.OpticalMoment

end

/-! Exact endpoint recursion for the newest-first Markov grid, with one earlier-endpoint cost per increment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
open private UV.OpticalPairVolume.step UV.OpticalPairVolume.start UV.OpticalPairVolume.push
  UV.OpticalPairVolume.step_integral UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid
open private UV.OpticalPairVolume.real_pair_read from UV.NeutralTipHeatIncrement

variable {t K : ℝ} (P : Cost) {N : ℕ}

def chain (N : ℕ) (ht : 0<t) : Test → ℕ → Test
  | F, 0 => F
  | F, n+1 => chain N ht (tilted P N ht F) n

theorem chain_norm (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (F : Test) (n : ℕ) :
    ‖vec (chain P N ht F n)‖ ≤ exp (n*t*rate K)*‖vec F‖ := by
  induction n generalizing F with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain]
    refine (ih _).trans ((mul_le_mul_of_nonneg_left (tilted_norm P hK cut ht h F)
      (exp_nonneg _)).trans_eq ?_)
    rw [←mul_assoc,←exp_add]
    push_cast
    ring_nf

def pairTerm (G F : Test) (x : ℝ) := ENNReal.ofReal (G.f x*F.f x)

theorem pair_le (G F : Test) :
    (∫⁻ x,pairTerm G F x ∂law) ≤ ENNReal.ofReal (‖vec G‖*‖vec F‖) := by
  letI : IsProbabilityMeasure law := neutral_density_data.1
  have i : Integrable (fun x=>G.f x*F.f x) law := by
    obtain ⟨C,b⟩ := G.bound
    obtain ⟨D,d⟩ := F.bound
    apply Integrable.of_bound (G.m.mul F.m).aestronglyMeasurable (C*D)
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (G.nn x) (F.nn x))).trans_le
      (mul_le_mul (b x) (d x) (F.nn x) ((G.nn x).trans (b x)))
  unfold pairTerm
  rw [←ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x=>mul_nonneg (G.nn x) (F.nn x)),
    wave_integral]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (vec G) (vec F)))
  rw [UV.OpticalPairVolume.real_pair_read (x:=vec G) (y:=vec F)
    (a:=fun r=>unitWave r*G.f r) (b:=fun r=>unitWave r*F.f r) (vec_coe G) (vec_coe F)]
  exact le_of_eq (integral_congr_ae (.of_forall fun _ => by ring))

def bill (N : ℕ) (t : ℝ) (p : NeutralGrid) (n : ℕ) :=
  ∑ i ∈ Finset.range n, t*clipped P N (p (i+1))

def gridPay (N : ℕ) (t : ℝ) (G F : Test) (n : ℕ) (p : NeutralGrid) :=
  ENNReal.ofReal (G.f (p n) * exp (bill P N t p n) * F.f (p 0))

theorem gridPay_meas (N : ℕ) (t : ℝ) (G F : Test) (n : ℕ) :
    Measurable (gridPay P N t G F n) := by
  have m : Measurable (fun p => bill P N t p n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((clip_m P N).comp (measurable_pi_apply _))
  exact (((G.m.comp (measurable_pi_apply n)).mul m.exp).mul
    (F.m.comp (measurable_pi_apply 0))).ennreal_ofReal

theorem bill_push (N : ℕ) (t : ℝ) (p : NeutralGrid) (x : ℝ) (n : ℕ) :
    bill P N t (UV.OpticalPairVolume.push (p,x)) (n+1)=
      t*clipped P N (p 0)+bill P N t p n := by
  rw [bill,Finset.sum_range_succ',add_comm]
  rfl

end UV.OpticalMoment

end

/-! Repeated integration against the ground transition, with every factor depending on the actual path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
open private UV.OpticalPairVolume.step UV.OpticalPairVolume.start UV.OpticalPairVolume.push
  UV.OpticalPairVolume.step_integral UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid
variable {t K : ℝ} (P : Cost) {N : ℕ}

theorem step_pay (N : ℕ) (ht : 0<t) (G F : Test) (n : ℕ) (p : NeutralGrid) :
    (∫⁻ q,gridPay P N t G F (n+1) q ∂UV.OpticalPairVolume.step t p) =
      gridPay P N t G (tilted P N ht F) n p := by
  rw [UV.OpticalPairVolume.step_integral ht p _ (gridPay_meas ..)]
  letI := (neutral_ground_kernel_markov ht).isProbabilityMeasure (p 0)
  let A := G.f (p n) * exp (bill P N t p n) * node P N t (p 0)
  have a : 0≤A := mul_nonneg (mul_nonneg (G.nn _) (exp_nonneg _)) (exp_nonneg _)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (A*F.f x) ∂neutralGroundKernel t (p 0) := by
      apply lintegral_congr
      intro x
      rw [gridPay,bill_push,exp_add]
      change ENNReal.ofReal (G.f (p n)*(node P N t (p 0)*exp (bill P N t p n))*F.f x)=_
      congr 1
      unfold A
      ring
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal
        ((test_integrable F (neutralGroundKernel t (p 0))).const_mul A)
        (.of_forall fun x=>mul_nonneg a (F.nn x)),integral_const_mul]
      change ENNReal.ofReal (A*evolve t F (p 0)) =
        ENNReal.ofReal (G.f (p n)*exp (bill P N t p n)*(node P N t (p 0)*evolve t F (p 0)))
      rw [show A=G.f (p n)*exp (bill P N t p n)*node P N t (p 0) by rfl,mul_assoc]

theorem joint_grid (N : ℕ) (ht : 0<t) (G F : Test) (n : ℕ) :
    (∫⁻ p,gridPay P N t G F n p ∂neutralGridLaw t n)=
      ∫⁻ x,pairTerm G (chain P N ht F n) x ∂law := by
  induction n generalizing F with
  | zero =>
    rw [neutralGridLaw,lintegral_map (gridPay_meas ..) UV.OpticalPairVolume.mstart]
    apply lintegral_congr
    intro x
    simp [gridPay,bill,chain,pairTerm,UV.OpticalPairVolume.start]
  | succ n ih =>
    rw [chain,←ih,neutralGridLaw,Measure.lintegral_bind
      (UV.OpticalPairVolume.step t).aemeasurable (gridPay_meas P N t G F (n+1)).aemeasurable]
    exact lintegral_congr (step_pay P N ht G F n)

theorem paid_grid (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (G F : Test) (n : ℕ) :
    (∫⁻ p,gridPay P N t G F n p ∂neutralGridLaw t n) ≤
      ENNReal.ofReal (‖vec G‖*(exp (n*t*rate K)*‖vec F‖)) := by
  rw [joint_grid P N ht]
  exact (UV.OpticalMoment.pair_le G (chain P N ht F n)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (chain_norm P hK cut ht h F n) (norm_nonneg _)))

end UV.OpticalMoment

end

/-! Reverse grid and its two true endpoints. The mesh tends to zero on the same dyadic sequence. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamAngular.mesh_zero UV.SeamAngular.node UV.SeamAngular.right_sum from UV.ContinueSeamClockLimit
variable {T : ℝ}
def tick (T : ℝ) (n : ℕ) := T/(2:ℝ)^n
def instant (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

theorem tick_pos (ht : 0<T) (n : ℕ) : 0<tick T n := div_pos ht (by positivity)
theorem tick_zero (T : ℝ) : Tendsto (tick T) atTop (𝓝 0) := UV.SeamAngular.mesh_zero T

theorem edge (T : ℝ) (n : ℕ) :
    instant T n 0=T ∧ instant T n (2^n)=0 := by
  unfold instant
  push_cast
  constructor
  · simp
  · field_simp; ring

def evaluate (T : ℝ) (f : ℝ→ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n),tick T n * f (instant T n (i+1))

theorem rotate_sum (g : ℕ→ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n,g (i+1))= (∑ i ∈ Finset.range n,g i)+(g n-g 0) := by
  have h := (Finset.sum_range_succ g n).symm.trans (Finset.sum_range_succ' g n)
  linarith only [h]

theorem quad_limit (ht : 0<T) {f : ℝ→ℝ} (cf : ContinuousOn f (Icc 0 T)) :
    Tendsto (evaluate T f) atTop (𝓝 (∫ v in (0:ℝ)..T,f v)) := by
  have a := UV.SeamAngular.right_sum ht cf
  have b := (tick_zero T).mul_const (f 0 - f T)
  rw [zero_mul] at b
  have z := a.add b
  rw [add_zero] at z
  apply z.congr
  intro n
  have h := rotate_sum (fun i => tick T n * f (instant T n i)) (2^n)
  rw [(edge T n).1,(edge T n).2,←mul_sub] at h
  exact h.symm

end UV.OpticalMoment

end

/-! Put both endpoint vectors on the same finite radial grid. Equality of pushforwards suffices, including for the exponential functional. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
variable {T : ℝ} (P : Cost)

theorem observe (v : ℝ) : Measurable (fun p : RadialHistory T => p.val v) :=
  ((continuous_eval_const _).comp continuous_subtype_val).measurable

def approxPay (N : ℕ) (G F : Test) (n : ℕ) (p : RadialHistory T) :=
  ENNReal.ofReal (G.f (p.val 0) * exp (evaluate T (fun t=>clipped P N (p.val t)) n) * F.f (p.val T))

theorem approx_meas (N : ℕ) (G F : Test) (n : ℕ) :
    Measurable (approxPay P N G F n (T:=T)) := by
  have m : Measurable (fun p : RadialHistory T =>
      evaluate T (fun t=>clipped P N (p.val t)) n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ((clip_m P N).comp (observe _))
  exact (((G.m.comp (observe 0)).mul m.exp).mul (F.m.comp (observe T))).ennreal_ofReal

theorem sample_grid (ht : 0<T) (N : ℕ) (G F : Test) (n : ℕ) :
    (∫⁻ p,approxPay P N G F n p ∂neutralContinuousRadialLaw ht) =
    ∫⁻ p,gridPay P N (tick T n) G F (2^n) p ∂neutralDyadicGrid T n := by
  let d := (2:ℕ)^n
  let Ψ (x : Fin (d+1)→ℝ) :=
    ENNReal.ofReal (G.f (x (Fin.last d)) * exp (∑ i : Fin d,tick T n * clipped P N (x i.succ)) *
      F.f (x 0))
  have mΨ : Measurable Ψ := by
    have m : Measurable (fun x : Fin (d+1)→ℝ =>
        ∑ i : Fin d,tick T n * clipped P N (x i.succ)) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
        ((clip_m P N).comp (measurable_pi_apply _))
    exact (((G.m.comp (measurable_pi_apply _)).mul m.exp).mul
      (F.m.comp (measurable_pi_apply _))).ennreal_ofReal
  let sample (p : NeutralGrid) (i : Fin (d+1)) := p i.val
  let read (p : RadialHistory T) (i : Fin (d+1)) := p.val (instant T n i.val)
  have mr : Measurable read := measurable_pi_lambda _ fun _=>observe _
  have ms : Measurable sample := measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have u : (neutralContinuousRadialLaw ht).map read=(neutralDyadicGrid T n).map sample :=
    neutral_continuous_radial_grid ht n
  have e := congrArg (fun μ=>∫⁻ x,Ψ x ∂μ) u
  dsimp only at e
  rw [lintegral_map mΨ mr,lintegral_map mΨ ms] at e
  have h (p : ℕ→ℝ) := Fin.sum_univ_eq_sum_range (fun i=>tick T n * clipped P N (p (i+1))) d
  have l (p : RadialHistory T) : Ψ (read p)=approxPay P N G F n p := by
    change ENNReal.ofReal (G.f (p.val (instant T n (2^n))) * exp (∑ i:Fin d,tick T n *
      clipped P N (p.val (instant T n (i.val+1)))) * F.f (p.val (instant T n 0)))=_
    rw [(edge T n).1,(edge T n).2]
    exact congrArg (fun a=>ENNReal.ofReal (G.f (p.val 0)*exp a*F.f (p.val T)))
      (h (fun i=>p.val (instant T n i)))
  have r (p : NeutralGrid) : Ψ (sample p)=gridPay P N (tick T n) G F (2^n) p :=
    congrArg (fun a=>ENNReal.ofReal (G.f (p d)*exp a*F.f (p 0))) (h p)
  simpa only [l,r] using e

end UV.OpticalMoment

end

/-! Pass from clipped, separated slices to a single exponential on the whole path with both endpoint observables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm
variable {T K : ℝ} (P : Cost)

def volumeTerm (V g f : ℝ→ℝ) (p : RadialHistory T) :=
  ENNReal.ofReal (g (p.val 0) * exp (neutralRadialOccupation V p) * f (p.val T))

theorem volumeTerm_meas (ht : 0<T) {V g f : ℝ→ℝ}
    (m : Measurable V) (mg : Measurable g) (mf : Measurable f) :
    Measurable (@volumeTerm T V g f) :=
  (((mg.comp (observe 0)).mul (UV.OpticalPairVolume.path_occupation_measurable ht.le m).exp).mul
    (mf.comp (observe T))).ennreal_ofReal

theorem fatou_cap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω→ℝ≥0∞} {g : ℕ→Ω→ℝ≥0∞} {C : ℝ≥0∞}
    (m : ∀ n,Measurable (g n)) (h : ∀ p,Tendsto (fun n=>g n p) atTop (𝓝 (f p)))
    (b : ∀ᶠ n in atTop,(∫⁻ p,g n p ∂μ)≤C) : (∫⁻ p,f p ∂μ) ≤ C := by
  calc
    _ = ∫⁻ p,liminf (fun n=>g n p) atTop ∂μ := lintegral_congr fun p=>(h p).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le m
    _ ≤ liminf (fun _ : ℕ=>C) atTop := liminf_le_liminf b
    _ = C := tendsto_const_nhds.liminf_eq

theorem clipped_path (ht : 0<T) (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (N : ℕ) (G F : Test) :
    (∫⁻ p,volumeTerm (clipped P N) G.f F.f p ∂neutralContinuousRadialLaw ht) ≤
      ENNReal.ofReal (‖vec G‖*(exp (T*rate K)*‖vec F‖)) := by
  apply fatou_cap _ (approx_meas P N G F)
  · intro p
    have c : ContinuousOn (fun v=>clipped P N (p.val v)) (Icc (0:ℝ) T) :=
      (P.cont.comp p.val.continuous.continuousOn p.property).inf continuousOn_const
    have h := Real.continuous_exp.continuousAt.tendsto.comp (quad_limit ht c)
    have a := (h.const_mul (G.f (p.val 0))).mul_const (F.f (p.val T))
    exact ENNReal.tendsto_ofReal a
  have e := ((tick_zero T).const_mul 2).mul_const (N:ℝ)
  rw [mul_zero,zero_mul] at e
  filter_upwards [e.eventually_lt_const zero_lt_one] with n hn
  rw [sample_grid P ht]
  have j := paid_grid P hK cut (tick_pos ht n) hn.le G F (2^n)
  have d : ((2^n:ℕ):ℝ)*tick T n=T := by
    unfold tick
    push_cast
    field_simp
  rw [d] at j
  exact j

theorem uncapped (ht : 0<T) (p : RadialHistory T) :
    ∀ᶠ N : ℕ in atTop,neutralRadialOccupation (clipped P N) p=neutralRadialOccupation P.V p := by
  have c : ContinuousOn (fun v=>P.V (p.val v)) (Icc (0:ℝ) T) :=
    P.cont.comp p.val.continuous.continuousOn p.property
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with N hN
  unfold neutralRadialOccupation
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.le] at hx
  exact min_eq_left ((le_abs_self _).trans ((b _ hx).trans hN))

end UV.OpticalMoment

end

/-! Bilinear estimate for arbitrary square-integrable endpoint ratios. Both endpoint functions and the full potential are uncapped in one Fatou step. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm
variable {T : ℝ} (P : Cost)

structure Boundary where
  f : ℝ→ℝ
  m : Measurable f
  nn : ∀ r,0≤f r
  sq : Integrable (fun r=>f r ^2) law

def size (G : Boundary) := sqrt (∫ r,G.f r ^2 ∂law)
def capTest (G : Boundary) (N : ℕ) : Test where
  f r := min (G.f r) (N:ℝ)
  m := G.m.min measurable_const
  nn r := le_min (G.nn _) (by positivity)
  bound := ⟨N,fun r => min_le_right _ _⟩

theorem capped_norm (G : Boundary) (N : ℕ) : ‖vec (capTest G N)‖ ≤ size G := by
  apply le_sqrt_of_sq_le
  rw [vec_sq]
  exact integral_mono_of_nonneg (.of_forall fun _=>sq_nonneg _) G.sq
    (.of_forall fun r=>pow_le_pow_left₀ ((capTest G N).nn r) (min_le_left _ _) _)

theorem all_endpoints (ht : 0<T) :
    ∃ C>0,∀ G F : Boundary,
      (∫⁻ p,volumeTerm P.V G.f F.f p ∂neutralContinuousRadialLaw ht) ≤
        ENNReal.ofReal (size G*(C*size F)) := by
  obtain ⟨K,hK,k⟩ := cut_tail P
  refine ⟨exp (T*rate K),exp_pos _,fun G F=>?_⟩
  let f (N : ℕ) := @volumeTerm T (clipped P N) (capTest G N).f (capTest F N).f
  have m (N) : Measurable (f N) :=
    volumeTerm_meas ht (clip_m P N) (capTest G N).m (capTest F N).m
  apply fatou_cap _ m
  · intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [uncapped P ht p,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (G.f (p.val 0))),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F.f (p.val T)))] with N u g a
    simp only [f,volumeTerm,capTest,min_eq_left g,min_eq_left a,u]
  exact .of_forall fun N => (clipped_path P ht hK k N _ _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul (capped_norm G N)
      (mul_le_mul_of_nonneg_left (capped_norm F N) (exp_nonneg _))
      (by positivity) (Real.sqrt_nonneg _)))

theorem boundary_finite (ht : 0<T) (G F : Boundary) :
    Integrable (fun p : RadialHistory T=>G.f (p.val 0) * exp (neutralRadialOccupation P.V p) *
      F.f (p.val T)) (neutralContinuousRadialLaw ht) := by
  obtain ⟨_,_,h⟩ := all_endpoints P ht
  have m := ((G.m.comp (observe 0)).mul
    (UV.OpticalPairVolume.path_occupation_measurable ht.le P.measurable).exp).mul (F.m.comp (observe T))
  refine ⟨m.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (G.nn _) (exp_nonneg _)) (F.nn _))]
  exact (h G F).trans_lt ENNReal.ofReal_lt_top

end UV.OpticalMoment

end

/-! The ground-state change of density is exact for every radial L² vector, even unbounded vectors and either singular endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

def ratio (v : RadialL2) (r : ℝ) := ‖v r‖/|unitWave r|

theorem wave_pos {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : 0<unitWave r :=
  mul_pos (sq_pos_of_pos hr.1) (neutral_profile_normalized.2.1 _ hr)

theorem scaled_square (v : RadialL2) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r^2*ratio v r^2=‖v r‖^2 := by
  rw [ratio,div_pow,sq_abs,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (wave_pos hr).ne')]

def endpoint (v : RadialL2) : Boundary where
  f := ratio v
  nn r := div_nonneg (norm_nonneg _) (abs_nonneg _)
  m := (Lp.stronglyMeasurable v).measurable.norm.div wave_m.abs
  sq := by
    unfold law
    rw [UV.OpticalPairVolume.prepared_weight_measure,integrable_withDensity_iff_integrable_smul'
      UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
    have i := (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable v).aestronglyMeasurable).mp (Lp.memLp _)
    apply i.congr
    filter_upwards [radial_in] with r hr
    change ‖v r‖^2=(ENNReal.ofReal (r^4*neutralProfile r^2)).toReal*ratio v r^2
    rw [ENNReal.toReal_ofReal (by positivity),←scaled_square v hr,unitWave]
    ring

theorem endpoint_norm (v : RadialL2) : size (endpoint v) = ‖v‖ := by
  have h : (∫ r,(endpoint v).f r^2 ∂law)=‖v‖^2 := by
    rw [wave_integral,←half_norm]
    exact integral_congr_ae (radial_in.mono fun _ hr => scaled_square v hr)
  rw [size,h,sqrt_sq (norm_nonneg _)]

def markedPath (P : Cost) {T : ℝ} (v w : RadialL2) (p : RadialHistory T) :=
  ratio v (p.val 0)*exp (neutralRadialOccupation P.V p)*ratio w (p.val T)

theorem positive_moment (P : Cost) {T : ℝ} (ht : 0<T) :
    ∃ C>0,∀ v w : RadialL2,
      Integrable (markedPath P v w) (neutralContinuousRadialLaw ht) ∧
      (∫ p,markedPath P v w p ∂neutralContinuousRadialLaw ht) ≤ ‖v‖*(C*‖w‖) := by
  obtain ⟨C,c,b⟩ := all_endpoints P ht
  refine ⟨C,c,fun v w=>?_⟩
  have i : Integrable (markedPath P v w) (neutralContinuousRadialLaw ht) :=
    boundary_finite P ht (endpoint v) (endpoint w)
  have a := b (endpoint v) (endpoint w)
  rw [endpoint_norm,endpoint_norm] at a
  refine ⟨i,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤‖v‖*(C*‖w‖))).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun p=>
    mul_nonneg (mul_nonneg ((endpoint v).nn _) (exp_nonneg _)) ((endpoint w).nn _))]
  exact a

end UV.OpticalMoment

end

/-! Below the inverse-square endpoint the occupied potential is infinitesimal in form norm, without restricting its coupling constant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
def inverse (s r : ℝ) := |r|^(-s)
theorem inverse_nn (s r : ℝ) : 0 ≤ inverse s r := Real.rpow_nonneg (abs_nonneg _) _
theorem inverse_ct (s : ℝ) : ContinuousOn (inverse s) (Ioi 0) := by
  apply continuous_abs.continuousOn.rpow_const
  exact fun r hr => Or.inl (abs_ne_zero.mpr (show 0<r from hr).ne')

def power {s : ℝ} (hs : s<2) : Cost where
  V := inverse s
  nn := inverse_nn _
  measurable := continuous_abs.measurable.pow_const _
  cont := inverse_ct s
  small := by
    have i : IntegrableOn (fun r:ℝ=>r^(-s+1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    apply Integrable.congr i
    filter_upwards [radial_in] with r hr
    rw [inverse,abs_of_pos hr.1,Real.rpow_add_one hr.1.ne',mul_comm]

def scale (P : Cost) {c : ℝ} (hc : 0≤c) : Cost where
  V r := c*P.V r
  nn r := mul_nonneg hc (P.nn _)
  measurable := measurable_const.mul P.measurable
  cont := continuousOn_const.mul P.cont
  small := (P.small.const_mul c).congr (.of_forall fun _=>by ring)

def plus (P Q : Cost) : Cost where
  V r := P.V r+Q.V r
  nn r := add_nonneg (P.nn _) (Q.nn _)
  measurable := P.measurable.add Q.measurable
  cont := P.cont.add Q.cont
  small := (P.small.add Q.small).congr (.of_forall fun r=>by simp [mul_add])

def occupy (P : Cost) {T : ℝ} (p : RadialHistory T) := neutralRadialOccupation P.V p

theorem sampled_cont (P : Cost) {T : ℝ} (p : RadialHistory T) :
    ContinuousOn (fun t=>P.V (p.val t)) (Icc 0 T) :=
  P.cont.comp p.val.continuous.continuousOn p.property

theorem occupy_nonneg (P : Cost) {T : ℝ} (ht : 0<T) (p : RadialHistory T) :
    0≤occupy P p := intervalIntegral.integral_nonneg ht.le fun _ _ => P.nn _

theorem occupy_scale (P : Cost) {T c : ℝ} (hc : 0≤c) (p : RadialHistory T) :
    occupy (scale P hc) p=c*occupy P p :=
  intervalIntegral.integral_const_mul c _

theorem occupy_add (P Q : Cost) {T : ℝ} (ht : 0<T) (p : RadialHistory T) :
    occupy (plus P Q) p=occupy P p+occupy Q p :=
  intervalIntegral.integral_add ((sampled_cont P p).intervalIntegrable_of_Icc ht.le)
    ((sampled_cont Q p).intervalIntegrable_of_Icc ht.le)

end UV.OpticalMoment

end

/-! The four optical occupation terms. The determinant exponent controls the anchor, the split and ordinary hop times under both scalar and spinor hypotheses. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair

structure Exponents where
  b : ℕ
  slots : b=0 ∨ b=1
  α : ℝ
  γ : ℝ
  ha : 0<α
  hg : 0<γ
  close : γ ≤ α/2
  sub : (3+2*(b:ℝ))*α/2<2

namespace Exponents

variable (E : Exponents)

def detPower := (3+2*(E.b:ℝ))*E.α/2
def plain := (E.b:ℝ)*E.α/2
def anchor := (3+(E.b:ℝ))*E.α/2

theorem powers :
    E.γ<2 ∧ (E.b:ℝ)*E.α<2 ∧ E.anchor≤E.detPower ∧ E.plain≤E.detPower ∧
    0≤E.plain ∧ 0≤E.detPower := by
  have hp : 0≤(E.b:ℝ)*E.α := mul_nonneg (by positivity) E.ha.le
  unfold anchor plain detPower
  have z:=E.sub
  have a:=E.ha
  have g:=E.close
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def cost := plus (plus (power (show (0:ℝ)<2 by norm_num)) (power E.sub))
  (plus (power E.powers.2.1) (power E.powers.1))

theorem formula {r : ℝ} (hr : 0<r) :
    E.cost.V r = 1+r^(-E.detPower)+r^(-((E.b:ℝ)*E.α))+r^(-E.γ) := by
  simp only [cost,plus,power,inverse,abs_of_pos hr,neg_zero,rpow_zero,detPower,add_assoc]

theorem dominates {r s : ℝ} (hr : 0<r) (hu : r≤1) (hs : s≤E.detPower) :
    1+r^(-s) ≤ E.cost.V r := by
  rw [formula E hr]
  have a := Real.rpow_le_rpow_of_exponent_ge hr hu (neg_le_neg hs)
  exact (add_le_add le_rfl a).trans
    ((le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))

theorem optical {r : ℝ} (hr : 0<r) (hu : r≤1) :
    r^(E.α/2)≤r^E.γ := rpow_le_rpow_of_exponent_ge hr hu E.close

def scalar : Exponents := ⟨0,.inl rfl,1,1/2,by norm_num,by norm_num,le_rfl,by norm_num⟩
def spinor : Exponents := ⟨1,.inr rfl,2/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

end Exponents

end UV.OpticalMoment

end

/-! Uniform estimates for a polynomial times the vacuum exponential, integrated against the same two endpoint vectors as the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm

variable {T : ℝ} (P : Cost)

theorem occupy_m (ht : 0<T) : Measurable (occupy P (T:=T)) :=
  UV.OpticalPairVolume.path_occupation_measurable ht.le P.measurable

theorem poly_bound (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0≤x) :
    (1+x)^n * exp (c*x) ≤ exp (((n:ℝ)+|c|)*x) := by
  have h : 1+x≤exp x := (add_comm 1 x).trans_le (Real.add_one_le_exp x)
  rw [add_mul,exp_add,exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h n)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hx)) (by positivity) (by positivity)

def volumePay (n : ℕ) (c : ℝ) (v w : RadialL2) (p : RadialHistory T) :=
  ratio v (p.val 0) * ((1+occupy P p)^n * exp (c*occupy P p)) * ratio w (p.val T)

theorem ratio_m (v : RadialL2) : Measurable (ratio v) := (endpoint v).m
theorem ratio_nn (v : RadialL2) (r : ℝ) : 0 ≤ ratio v r := (endpoint v).nn _

theorem polynomial_moments (ht : 0<T) (n : ℕ) (c : ℝ) :
    ∃ C>0,∀ v w : RadialL2,
      Integrable (volumePay P n c v w) (neutralContinuousRadialLaw ht) ∧
      (∫ p,volumePay P n c v w p ∂neutralContinuousRadialLaw ht) ≤ ‖v‖*(C*‖w‖) := by
  have pp : 0≤(n:ℝ)+|c| := by positivity
  obtain ⟨C,h,b⟩ := positive_moment (scale P pp) ht
  refine ⟨C,h,fun v w=>?_⟩
  have dom (p : RadialHistory T) : volumePay P n c v w p ≤ markedPath (scale P pp) v w p := by
    unfold markedPath volumePay
    rw [show neutralRadialOccupation (scale P pp).V p=_ from occupy_scale P pp p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (poly_bound n c (occupy_nonneg P ht p)) (ratio_nn ..)) (ratio_nn ..)
  have nn (p : RadialHistory T) : 0 ≤ volumePay P n c v w p := by
    have a := ratio_nn v (p.val 0)
    have d := ratio_nn w (p.val T)
    have u := occupy_nonneg P ht p
    unfold volumePay
    positivity
  have m : Measurable (volumePay P n c v w (T:=T)) :=
    (((ratio_m v).comp (observe 0)).mul (((measurable_const.add (occupy_m P ht)).pow_const n).mul
      (measurable_const.mul (occupy_m P ht)).exp)).mul ((ratio_m w).comp (observe T))
  obtain ⟨a,z⟩ := b v w
  have i := a.mono' m.aestronglyMeasurable (ae_of_all _ fun p =>
    (Real.norm_of_nonneg (nn p)).trans_le (dom p))
  exact ⟨i,(integral_mono i a dom).trans z⟩

end UV.OpticalMoment

end

/-! The model parameters and the actual path clock. One cubic box is a special case of three positive reciprocal spacings. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

abbrev Site := OrderedHopWinding
abbrev Photon := Site × ℝ
abbrev photonLaw : Measure Photon := Measure.count.prod volume

structure Model where
  E : Exponents
  m : ℝ
  g : ℝ
  T : ℝ
  κ : ℝ
  a : ℝ
  δ : Fin 3→ℝ
  d : ℝ
  hm : 0<m
  ht : 0<T
  hk : 0<κ
  ha : 0<a
  hd : 0<d
  gap : ∀ i,d≤δ i

namespace Model
variable (M : Model)

abbrev Path := RadialHistory M.T
abbrev law := neutralContinuousRadialLaw M.ht
abbrev slab := (volume : Measure ℝ).restrict (Ioc 0 M.T)
def momentum (k : Site) := orderedTorusMomentum M.δ k
def pulse (r : ℝ) := |r|^(M.E.α/2)
def width (r : ℝ) := M.a * |r|^M.E.γ
def aperture (p : M.Path) (t : ℝ) := M.width (p.val t)
def inside (p : M.Path) := ∀ t ∈ Icc (0:ℝ) M.T,p.val t≤1

def demand (p : M.Path) (t : ℝ) := M.E.cost.V (p.val t)
def B (p : M.Path) := occupy M.E.cost p
def size (p : M.Path) := 1+M.B p

theorem B_nonneg (p : M.Path) : 0≤M.B p := occupy_nonneg M.E.cost M.ht p
theorem size_one (p : M.Path) : 1≤M.size p := le_add_of_nonneg_right (M.B_nonneg p)
theorem good : ∀ᵐ p ∂M.law, M.inside p := neutral_continuous_radial_wall M.ht
theorem spacings (i : Fin 3) : 0<M.δ i := M.hd.trans_le (M.gap i)
theorem freq_pos {k : Site} (h : k≠0) : 0<‖M.momentum k‖ :=
  M.hd.trans_le (ordered_torus_gap M.hd M.gap h)

theorem pulse_pos {r : ℝ} (h : 0<r) : 0<M.pulse r :=
  rpow_pos_of_pos (abs_pos.mpr h.ne') _
theorem width_pos {r : ℝ} (h : 0<r) : 0<M.width r :=
  mul_pos M.ha (rpow_pos_of_pos (abs_pos.mpr h.ne') _)
theorem width_nn (r : ℝ) : 0≤M.width r := mul_nonneg M.ha.le (rpow_nonneg (abs_nonneg _) _)
theorem width_meas : Measurable M.width := measurable_const.mul (continuous_abs.measurable.pow_const _)
theorem aperture_m (p : M.Path) : Measurable (M.aperture p) :=
  M.width_meas.comp p.val.continuous.measurable

theorem comparison {r : ℝ} (h : r∈Ioc (0:ℝ) 1) :
    M.a*M.pulse r≤M.width r ∧ M.width r≤M.a ∧ M.pulse r≤1 := by
  unfold width pulse
  rw [abs_of_pos h.1]
  exact ⟨mul_le_mul_of_nonneg_left (M.E.optical h.1 h.2) M.ha.le,
    mul_le_of_le_one_right M.ha.le (rpow_le_one h.1.le h.2 M.E.hg.le),
    rpow_le_one h.1.le h.2 (half_pos M.E.ha).le⟩

theorem demand_int (p : M.Path) : Integrable (M.demand p) M.slab :=
  ((sampled_cont M.E.cost p).integrableOn_Icc).mono_set Ioc_subset_Icc_self
theorem demand_m (p : M.Path) : Measurable (M.demand p) :=
  M.E.cost.measurable.comp p.val.continuous.measurable

theorem demand_total (p : M.Path) :
    (∫⁻ t, ENNReal.ofReal (M.demand p t) ∂M.slab) = ENNReal.ofReal (M.B p) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (M.demand_int p)
    (ae_of_all _ fun _=>M.E.cost.nn _),B,occupy,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]
  rfl

theorem inverse_width {r : ℝ} (p : 0<r) :
    (M.width r)⁻¹≤M.a⁻¹*M.E.cost.V r := by
  rw [width,abs_of_pos p,mul_inv_rev,mul_comm _ (M.a⁻¹),M.E.formula p,rpow_neg p.le M.E.γ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (add_nonneg zero_le_one (rpow_nonneg p.le _)) (rpow_nonneg p.le _)))
      (inv_nonneg.mpr M.ha.le)

end Model

end UV.OpticalMoment

end

/-! The time connection is integrated at its actual moving readout depth. Square each endpoint in its own carrier frequency before summing the full spatial Coulomb kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open private UV.MovingChargedDepth.scalar_end_square from UV.MovingIntervalFourier
namespace Model

variable (M : Model)

def primitive (p : M.Path) (t : ℝ) (z : Photon) :=
  scalarEnd (M.aperture p) 0 t z.2 (M.momentum z.1)

def coulomb (p : M.Path) (t : ℝ) (z : Photon) :=
  if z.1=0 then 0 else ‖M.primitive p t z‖/‖M.momentum z.1‖

def row (p : M.Path) (k : Site) (s : ℝ) :=
  if k=0 then (0:ℝ≥0∞) else
    ENNReal.ofReal (exp (-(2*M.aperture p s*‖M.momentum k‖))/‖M.momentum k‖^2)

theorem coulomb_nn (p : M.Path) (t : ℝ) (z : Photon) : 0≤M.coulomb p t z := by
  unfold coulomb
  split <;> positivity

theorem row_m (p : M.Path) (k : Site) : Measurable (M.row p k) := by
  unfold row
  by_cases h : k=0
  · simp only [if_pos h]
    exact measurable_const
  · simp only [if_neg h]
    exact ((((measurable_const.mul (M.aperture_m p)).mul_const _).neg.exp).div_const _).ennreal_ofReal

theorem primitive_square (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    (∫⁻ ν : ℝ, ENNReal.ofReal (M.coulomb p t (k,ν)^2)) ≤
      ENNReal.ofReal (2*π) * ∫⁻ s,M.row p k s ∂M.slab := by
  by_cases h : k=0
  · simp [coulomb,row,h]
  let a:=‖M.momentum k‖
  let f (s : ℝ):=exp (-(2*M.aperture p s*a))/a^2
  have i : IntegrableOn f (Ioc 0 t) := by
    have m : Measurable f :=
      (((measurable_const.mul (M.aperture_m p)).mul_const _).neg.exp).div_const _
    apply Integrable.of_bound m.aestronglyMeasurable (1/a^2)
    filter_upwards with s
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (by norm_num) (M.width_nn _)) (norm_nonneg _)))
  obtain ⟨u,e⟩:=UV.MovingChargedDepth.scalar_end_square (M.aperture p) (M.aperture_m p)
    (fun _=>M.width_nn _) 0 t (M.momentum k)
  simp only [coulomb,h,if_false,div_pow,primitive]
  rw [←ofReal_integral_eq_lintegral_ofReal (u.div_const (a^2))
    (ae_of_all _ fun _=>div_nonneg (sq_nonneg _) (sq_nonneg _)),integral_div,e,uIoc_of_le ht.1,
    mul_div_assoc,ENNReal.ofReal_mul (p:=2*π) (by positivity)]
  apply mul_le_mul' le_rfl
  have eq : (∫ s in Ioc 0 t,exp (-2*M.aperture p s*‖M.momentum k‖))/a^2 = ∫ s in Ioc 0 t,f s := by
    unfold f a
    simp_rw [neg_mul,integral_div]
  rw [eq,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun s=>by unfold f;positivity)]
  exact (setLIntegral_mono_set (f:=fun s=>ENNReal.ofReal (f s))
    (Ioc_subset_Ioc_right ht.2)).trans_eq (lintegral_congr fun s=>by simp only [row,if_neg h]; rfl)

def AC := 26/M.d^2/(2*M.d)*M.a⁻¹

theorem AC_pos : 0<M.AC := by
  have d:=M.hd
  have a:=M.ha
  unfold AC
  positivity

theorem row_sum (p : M.Path) {s : ℝ} (hs : s∈Ioc (0:ℝ) M.T) :
    (∑' k,M.row p k s)≤ENNReal.ofReal M.AC*ENNReal.ofReal (M.demand p s) := by
  have r:=p.property s (Ioc_subset_Icc_self hs)
  have h:=M.width_pos r
  have d:=M.hd
  refine (ordered_torus_spatial_chord_budgets M.hd M.gap h).2.trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul M.AC_pos.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 26/M.d^2/(2*M.d)*(M.width (p.val s))⁻¹ := by field_simp
    _ ≤ 26/M.d^2/(2*M.d)*(M.a⁻¹*M.E.cost.V (p.val s)) :=
      mul_le_mul_of_nonneg_left (M.inverse_width r) (by positivity)
    _ = _ := by rw [AC,demand,mul_assoc]

theorem temporal (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    (∫⁻ z,ENNReal.ofReal (M.coulomb p t z ^2) ∂photonLaw) ≤
      ENNReal.ofReal (2*π*M.AC*M.B p) := by
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  refine (ENNReal.tsum_le_tsum (M.primitive_square p ht)).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun k=>(M.row_m p k).aemeasurable),
    ENNReal.ofReal_mul (mul_nonneg (by positivity) M.AC_pos.le),
    ENNReal.ofReal_mul (q:=M.AC) (by positivity),mul_assoc,←M.demand_total,
    ←lintegral_const_mul _ (M.demand_m p).ennreal_ofReal]
  exact mul_le_mul' le_rfl (lintegral_mono_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs=>M.row_sum p hs))

end Model

end UV.OpticalMoment

end

/-! A single transverse end with the heat-width factor from the Wilson derivative. Two squared ends can be integrated at unrelated times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable (M : Model)

def lineT (z : Photon) :=
  if z.1=0 then 0 else (z.2^2+‖M.momentum z.1‖^2)⁻¹

def trans (r : ℝ) (z : Photon) :=
  M.pulse r*exp (-(M.width r*‖M.momentum z.1‖))*sqrt (M.lineT z)

theorem lineT_nn (z : Photon) : 0≤M.lineT z := by
  unfold lineT
  split <;> positivity

theorem trans_nn (r : ℝ) (z : Photon) : 0≤M.trans r z :=
  mul_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (exp_nonneg _)) (sqrt_nonneg _)

theorem transverse_entry (r : ℝ) (z : Photon) :
    M.trans r z ^2 = M.pulse r ^2 * orderedTorusTransverse M.δ (M.width r) z.1 z.2 := by
  rw [trans,mul_pow,mul_pow,sq_sqrt (M.lineT_nn _),sq (exp _),←exp_add,
    show -(M.width r*‖M.momentum z.1‖)+ -(M.width r*‖M.momentum z.1‖)=
      -(2*M.width r*‖M.momentum z.1‖) by ring]
  by_cases h : z.1=0
  · simp [lineT,orderedTorusTransverse,h]
  · simp [lineT,orderedTorusTransverse,h,momentum,div_eq_mul_inv,mul_assoc]

def AT := π*(26/M.d)*exp (2*M.a*M.d)/(2*M.a*M.d)^2

theorem AT_pos : 0<M.AT := by
  have d:=M.hd
  have a:=M.ha
  unfold AT
  positivity

theorem calibrated (r : ℝ) (h : r∈Ioc (0:ℝ) 1) :
    M.pulse r^2*(π*((26/M.d)*(exp (2*M.width r*M.d)/(2*M.width r*M.d)^2))) ≤ M.AT := by
  have pw:=M.width_pos h.1
  have pa:=M.ha
  have pd:=M.hd
  obtain ⟨k,u,_⟩:=M.comparison h
  have q:=pow_le_pow_left₀ (mul_nonneg pa.le (M.pulse_pos h.1).le) k 2
  have e:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by norm_num : (0:ℝ)≤2)) pd.le)
  have H:=mul_le_mul q e (exp_nonneg _) (sq_nonneg _)
  unfold AT
  field_simp
  convert H using 1 <;> ring

theorem transverse (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
    (∫⁻ z,ENNReal.ofReal (M.trans r z ^2) ∂photonLaw)≤ENNReal.ofReal M.AT := by
  have pw:=M.width_pos hr.1
  have d:=M.hd
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  simp only [transverse_entry, ENNReal.ofReal_mul (sq_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (ordered_torus_photon_time M.hd M.gap (M.width r) _).1,ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (ordered_torus_spatial_chord_budgets M.hd M.gap pw).1)).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul pi_pos.le,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (M.calibrated r hr)

end Model

end UV.OpticalMoment

end

/-! Time-dependent off-diagonal hopping on one polarized pair. Construct the incoming column by a convergent ordered expansion without assuming small hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

abbrev Pair := ℂ × ℂ

def drive (m : ℝ) (w : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun z := (-m*z.1+w*z.2,conj w*z.1+m*z.2)
  map_add' x y := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; all_goals ring

theorem velocity (m : ℝ) (w : ℂ) (z : Pair) :
    ‖drive m w z‖ ≤ (|m|+‖w‖)*‖z‖ := by
  have a := norm_fst_le z
  have b := norm_snd_le z
  rw [add_mul,Prod.norm_def]
  apply max_le
  · refine (norm_add_le (-((m:ℂ))*z.1) (w*z.2)).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _))
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  · refine (norm_add_le (conj w*z.1) ((m:ℂ)*z.2)).trans ?_
    rw [norm_mul,RCLike.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg _))
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))

theorem driven {V : ℝ→ℂ} {Z : ℝ→Pair} (m : ℝ) (v : Continuous V) (z : Continuous Z) :
    Continuous (fun s=>drive m (V s) (Z s)) :=
  ((continuous_const.mul z.fst).add (v.mul z.snd)).prodMk
    (((continuous_star.comp v).mul z.fst).add (continuous_const.mul z.snd))

variable (m : ℝ) (V : ℝ→ℂ)

def iter : ℕ→ℝ→Pair
  | 0, _ => (0,1)
  | n+1,t => ∫ s in (0:ℝ)..t,drive m (V s) (iter n s)

theorem iter_ct (v : Continuous V) (n : ℕ) : Continuous (iter m V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (fun a b => (driven m v ih).intervalIntegrable a b) 0

def lump (C : ℝ) (n : ℕ) (t : ℝ) := (C*t)^n/(n.factorial:ℝ)

theorem next_lump (C : ℝ) (n : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t,C*lump C n s)=lump C (n+1) t := by
  simp only [lump,mul_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,
    Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_div_div]
  ring

end Flow

end UV.OpticalMoment

end

/-! Factorial control on every bounded time interval, also for the reversed and complex-phase hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m C R t : ℝ} {V : ℝ→ℂ}

theorem majorant_step {F : ℝ→Pair} {n : ℕ}
    (bound : ∀ s, |s|≤R → ‖F s‖≤C*lump C n |s|) (ht : |t|≤R) :
    ‖∫ s in (0:ℝ)..t,F s‖ ≤ lump C (n+1) |t| := by
  rw [←next_lump]
  have i : IntervalIntegrable (fun s=>C*lump C n s) volume 0 |t| :=
    (show Continuous (fun s=>C*lump C n s) from by unfold lump; fun_prop).intervalIntegrable _ _
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at i ht ⊢
    refine intervalIntegral.norm_integral_le_of_norm_le p ?_ i
    exact ae_of_all _ fun s hs=>by
      have h := abs_of_pos hs.1
      simpa only [h] using bound s (h.trans_le (hs.2.trans ht))
  · have e : (∫ s in (0:ℝ)..t,F s) = -(∫ s in (0:ℝ)..|t|,F (-s)) := by
      rw [intervalIntegral.integral_comp_neg,abs_of_nonpos p,neg_neg,neg_zero,
        intervalIntegral.integral_symm]
    rw [e,norm_neg]
    refine intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg _) ?_ i
    exact ae_of_all _ fun s hs=>by
      have h : |-s|=s := (abs_neg _).trans (abs_of_pos hs.1)
      simpa only [h] using bound (-s) (h.trans_le (hs.2.trans ht))

theorem iter_bound (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ) :
    ∀ t,|t|≤R → ‖iter m V n t‖ ≤ lump C n |t| := by
  induction n with
  | zero =>
    intro t _
    simp [iter,lump,Prod.norm_def]
  | succ n ih =>
    intro t ht
    rw [iter]
    refine majorant_step (fun s hs=>?_) ht
    exact (velocity ..).trans (mul_le_mul (b s hs) (ih s hs) (norm_nonneg _) hc)

theorem iter_disk (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ)
    (ht : |t|≤R) : ‖iter m V n t‖ ≤ lump C n R := by
  apply (iter_bound hc b n t ht).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ht hc) _) (by positivity)

theorem disk_bound (m : ℝ) (v : Continuous V) (R : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ s,|s|≤R → |m|+‖V s‖≤C := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn v.continuousOn
  exact ⟨|m|+|B|,by positivity,fun s hs =>
    add_le_add le_rfl ((h s (abs_le.mp hs)).trans (le_abs_self _))⟩

def series (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ∑' n,iter m V n t

theorem series_sum (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasSum (fun n=>iter m V n t) (series m V t) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  exact ((Real.summable_pow_div_factorial (C*|t|)).of_norm_bounded
    (fun n=>iter_disk h b n le_rfl)).hasSum

theorem series_ct (m : ℝ) (v : Continuous V) : Continuous (series m V) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,h,b⟩ := disk_bound m v (|t|+1)
  have a : ContinuousOn (series m V) (Icc (-(|t|+1)) (|t|+1)) :=
    continuousOn_tsum (fun n=>(iter_ct m V v n).continuousOn)
      (Real.summable_pow_div_factorial (C*(|t|+1)))
      (fun n _ hs=>iter_disk h b n (abs_le.mpr hs))
  exact a.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

end Flow

end UV.OpticalMoment

end

/-! The incoming transfer solves the exact carrier equation with the occupied onsite initial condition. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m : ℝ) {V : ℝ→ℂ}

theorem series_fixed (v : Continuous V) (t : ℝ) :
    series m V t = ((0,1):Pair) + ∫ s in (0:ℝ)..t,drive m (V s) (series m V s) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  have a : ∀ s∈uIoc 0 t,|s|≤|t| := by
    intro s hs
    rcases le_total 0 t with p|p
    · rw [uIoc_of_le p] at hs
      rw [abs_of_nonneg p,abs_of_pos hs.1]
      exact hs.2
    · rw [uIoc_of_ge p] at hs
      rw [abs_of_nonpos hs.2,abs_of_nonpos p]
      exact neg_le_neg hs.1.le
  let f (n : ℕ) (s : ℝ) := drive m (V s) (iter m V n s)
  have lim : HasSum (fun n => iter m V (n+1) t)
      (∫ s in (0:ℝ)..t,drive m (V s) (series m V s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=f) (f:=fun s=>drive m (V s) (series m V s))
      (fun n _=>C*lump C n |t|) (fun n=>(driven m v (iter_ct m V v n)).aestronglyMeasurable)
      (fun n=>ae_of_all _ fun s hs=>?_) (ae_of_all _ fun s _=>?_) intervalIntegrable_const
      (ae_of_all _ fun s _=>?_)
    · exact (velocity ..).trans (mul_le_mul (b s (a s hs)) (iter_disk h b n (a s hs)) (norm_nonneg _) h)
    · exact (Real.summable_pow_div_factorial (C*|t|)).mul_left C
    · exact (series_sum m v s).mapL (drive m (V s)).toContinuousLinearMap
  have hsum := (series_sum m v t).summable
  rw [series,hsum.tsum_eq_zero_add,lim.tsum_eq]
  rfl

theorem series_zero (v : Continuous V) : series m V 0=(0,1) := by
  rw [series_fixed m v,intervalIntegral.integral_same,add_zero]

theorem series_deriv (v : Continuous V) (t : ℝ) :
    HasDerivAt (series m V) (drive m (V t) (series m V t)) t := by
  have h := driven m v (series_ct m v)
  have g := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have e : series m V = fun u=> ((0,1):Pair) + ∫ s in (0:ℝ)..u,drive m (V s) (series m V s) :=
    funext (series_fixed m v)
  exact (g.const_add ((0,1):Pair)).congr_of_eventuallyEq (.of_forall fun s=>congrFun e s)

def x (V : ℝ→ℂ) (t : ℝ) := (series m V t).1
def y (V : ℝ→ℂ) (t : ℝ) := (series m V t).2

theorem x_zero (v : Continuous V) : x m V 0=0 := by rw [x,series_zero m v]
theorem y_zero (v : Continuous V) : y m V 0=1 := by rw [y,series_zero m v]

theorem dx (v : Continuous V) (t : ℝ) :
    HasDerivAt (x m V) (-m*x m V t+V t*y m V t) t :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

theorem dy (v : Continuous V) (t : ℝ) :
    HasDerivAt (y m V) (conj (V t)*x m V t+m*y m V t) t :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

end Flow

end UV.OpticalMoment

end

/-! Joint path, momentum and time measurability for the exact columns. This argument integrates only deterministic ordered times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem moving_window {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in Ioc (u q) (v q),F q t) := by
  let S := {z : Ω × ℝ | z.2∈Ioc (u z.1) (v z.1)}
  have m : MeasurableSet S :=
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
  have a := (h.indicator m).stronglyMeasurable.integral_prod_right' (ν:=volume)
  convert a.measurable using 1
  funext q
  rw [←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp [Set.indicator,S]

theorem moving_integral {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in u q..v q,F q t) :=
  (moving_window hu hv h).sub (moving_window hv hu h)

variable {V : Ω→ℝ→ℂ} (m : ℝ)
theorem iter_m (mV : Measurable (Function.uncurry V)) (n : ℕ) :
    Measurable (fun z : Ω × ℝ=>iter m (V z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let j : (Ω × ℝ) × ℝ → Ω × ℝ := fun z=>(z.1.1,z.2)
    have h : Measurable j := measurable_fst.fst.prodMk measurable_snd
    have b : Measurable (fun z : (Ω × ℝ) × ℝ =>
        drive m (V z.1.1 z.2) (iter m (V z.1.1) n z.2)) :=
      ((measurable_const.mul (ih.comp h).fst).add ((mV.comp h).mul (ih.comp h).snd)).prodMk
        (((continuous_star.measurable.comp (mV.comp h)).mul (ih.comp h).fst).add
          (measurable_const.mul (ih.comp h).snd))
    simp only [iter]
    exact moving_integral (Ω:=Ω × ℝ) (E:=Pair) (v:=Prod.snd) (u:=fun _=>0) (F:=fun z t=>
      drive m (V z.1 t) (iter m (V z.1) n t)) measurable_const measurable_snd b

theorem series_m (mV : Measurable (Function.uncurry V)) (c : ∀ q,Continuous (V q)) :
    Measurable (fun z : Ω × ℝ=>series m (V z.1) z.2) :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (fun s => Finset.measurable_sum s (fun n _ => iter_m m mV n))
    (tendsto_pi_nhds.mpr fun z => series_sum m (c z.1) z.2)

end Flow

end UV.OpticalMoment

end

/-! Joint measurability, including the moving limit of the temporal primitive. No differentiability of the radial history is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable (M : Model) {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {s : Ω→ℝ} {z : Ω→Photon}

theorem eval_m (hp : Measurable p) (hs : Measurable s) :
    Measurable (fun u=> (p u).val (s u)) := by
  have h : Measurable (fun x : M.Path × ℝ => x.1.val x.2) :=
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
  exact h.comp (hp.prodMk hs)

theorem wave_m {ν : Ω→ℝ} (hn : Measurable ν) (hs : Measurable s) :
    Measurable (fun u=>UV.openingFourierWave (ν u) (s u)) := by
  unfold UV.openingFourierWave
  exact Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp hn).mul
      (Complex.continuous_ofReal.measurable.comp hs)).mul_const Complex.I)

theorem waveNumber (hz : Measurable z) :
    Measurable (fun u=>‖M.momentum (z u).1‖) :=
  (measurable_of_countable (fun k=>‖M.momentum k‖)).comp hz.fst

theorem lineT_m (hz : Measurable z) : Measurable (fun u=>M.lineT (z u)) :=
  Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst) measurable_const
    ((hz.snd.pow_const (2:ℕ)).add ((M.waveNumber hz).pow_const (2:ℕ))).inv

theorem trans_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.trans ((p u).val (s u)) (z u)) := by
  have e:=M.eval_m hp hs
  exact ((e.abs.pow_const (M.E.α/2)).mul (((M.width_meas.comp e).mul
    (M.waveNumber hz)).neg.exp)).mul (continuous_sqrt.measurable.comp (M.lineT_m hz))

theorem primitive_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.primitive (p u) (s u) (z u)) := by
  unfold primitive scalarEnd intervalAmplitude
  apply Flow.moving_integral measurable_const hs
  have e:= M.eval_m (hp.comp (measurable_fst (β:=ℝ))) measurable_snd
  have b : Measurable (fun a : Ω×ℝ=>‖M.momentum (z a.1).1‖) :=
    (M.waveNumber hz).comp measurable_fst
  exact (Complex.continuous_ofReal.measurable.comp
    (((M.width_meas.comp e).neg.mul b).exp)).mul
      (wave_m (hz.snd.comp measurable_fst) measurable_snd)

theorem coulomb_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.coulomb (p u) (s u) (z u)) :=
  Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst) measurable_const
    ((M.primitive_m hp hs hz).norm.div (M.waveNumber hz))

end Model

end UV.OpticalMoment

end

/-! The indefinite onsite flux is strictly positive along every incoming column, even with a varying angular character. Removing the free onsite exponential still leaves a positive lower bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m : ℝ} {V : ℝ→ℂ}

def flux (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2-‖x m V t‖^2
def mass (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2+‖x m V t‖^2
def off (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (V t*y m V t*conj (x m V t)).re

theorem sq_derivative {f : ℝ→ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s=>‖f s‖^2) (2*(z*conj (f t)).re) t := by
  have a := h.norm_sq
  change HasDerivAt _ (2*⟪f t,z⟫_ℝ) t at a
  exact a

theorem dx2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖x m V s‖^2)
      (2*(-m*‖x m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dx m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem dy2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖y m V s‖^2)
      (2*(m*‖y m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dy m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem dflux (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (flux m V) (2*m*mass m V t) t := by
  convert (dy2 m v t).sub (dx2 m v t) using 1
  unfold mass
  ring

theorem dmass (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (mass m V) (2*m*flux m V t+4*off m V t) t := by
  convert (dy2 m v t).add (dx2 m v t) using 1
  unfold flux
  ring

theorem flux_mono (hm : 0<m) (v : Continuous V) : Monotone (flux m V) :=
  monotone_of_hasDerivAt_nonneg (dflux m v) fun t =>
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem flux_one (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1≤flux m V t := by
  have a := flux_mono hm v ht
  simpa only [show flux m V 0=1 by simp [flux,x_zero m v,y_zero m v]] using a

theorem separation (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    ‖x m V t‖<‖y m V t‖ := by
  have a:=flux_one hm v ht
  unfold flux at a
  nlinarith only [a,norm_nonneg (x m V t),norm_nonneg (y m V t)]

theorem flux_grows (hm : 0<m) (v : Continuous V) :
    Monotone (fun t=>exp (-(2*m*t))*flux m V t) := by
  apply monotone_of_hasDerivAt_nonneg (fun t=>
    ((((hasDerivAt_id' t).const_mul (2*m)).neg).exp).mul (dflux m v t))
  intro t
  change 0 ≤ exp (-(2*m*t)) * (-(2*m*1)) * flux m V t +
    exp (-(2*m*t)) * (2*m*mass m V t)
  unfold flux mass
  nlinarith only [mul_nonneg (mul_nonneg (exp_nonneg (-(2*m*t))) hm.le) (sq_nonneg ‖x m V t‖)]

theorem normalized_lower (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1 ≤ exp (-(m*t))*‖y m V t‖ := by
  have a := flux_grows hm v ht
  have e : flux m V 0=1 := by simp [flux,x_zero m v,y_zero m v]
  dsimp only at a
  rw [e,mul_zero,neg_zero,exp_zero,mul_one] at a
  have z : 1≤(exp (-(m*t))*‖y m V t‖)^2 := by
    rw [mul_pow,sq (exp _),←exp_add,show -(m*t)+ -(m*t)=-(2*m*t) by ring]
    exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (exp_nonneg _))
  nlinarith only [z,mul_nonneg (exp_nonneg (-(m*t))) (norm_nonneg (y m V t))]

end Flow

end UV.OpticalMoment

end

/-! Control the cone aperture by the time integral of the squared hopping. In particular there is no path minimum in this estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

theorem flow_quant {f : ℝ→ℝ} (h : ∀ t,0≤t → ∃ a≤0,HasDerivAt f a t) :
    AntitoneOn f (Ici 0) := by
  have u (t : ℝ) (p : t∈Ici (0:ℝ)) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨a,ha,hd⟩ := h t p
    exact ⟨hd.differentiableAt,hd.deriv.trans_le ha⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht=>(u t ht).1.continuousAt.continuousWithinAt)
    (fun t ht=>(u t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht=>(u t (interior_subset ht)).2)

def accum (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖^2

theorem accum_d (v : Continuous V) (t : ℝ) : HasDerivAt (accum V) (‖V t‖^2) t :=
  intervalIntegral.integral_hasDerivAt_right ((v.norm.pow 2).intervalIntegrable 0 t)
    (v.norm.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter (v.norm.pow 2).continuousAt

theorem accum_mono (v : Continuous V) : Monotone (accum V) :=
  monotone_of_hasDerivAt_nonneg (accum_d v) fun _ => sq_nonneg _

theorem accum_nn (V : ℝ→ℂ) (ht : 0≤t) : 0≤accum V t :=
  intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _

theorem off_le (m : ℝ) (V : ℝ→ℂ) (t : ℝ) :
    off m V t ≤ ‖V t‖*‖y m V t‖*‖x m V t‖ := by
  unfold off
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

theorem quotient_slope {a b u c j : ℝ} (hm : 0<m) (hj : 0<j) (e : j=b^2-a^2)
    (hc : c≤u*b*a) :
    4*m * ((2*(-m*a^2+c)*j - a^2*(2*m*(b^2+a^2)))/j^2) - u^2 ≤ 0 := by
  rw [sub_nonpos,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hj)]
  have h := mul_le_mul_of_nonneg_right hc (show 0≤8*m*j by positivity)
  have k := sq_nonneg (4*m*a*b-u*j)
  nlinarith only [h,k,congrArg (fun z=>8*m^2*a^2*z) e]

theorem aperture (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    4*m*(‖x m V t‖^2/flux m V t) ≤ accum V t := by
  let f (s : ℝ) := 4*m*(‖x m V s‖^2/flux m V s)-accum V s
  have h : AntitoneOn f (Ici 0) := by
    apply flow_quant
    intro s hs
    have j := zero_lt_one.trans_le (flux_one hm v hs)
    refine ⟨_,?_,(((dx2 m v s).div (dflux m v s) j.ne').const_mul (4*m)).sub (accum_d v s)⟩
    exact quotient_slope hm j rfl (off_le ..)
  have a := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have z : f 0=0 := by simp [f,x_zero m v,accum]
  exact sub_nonpos.mp (a.trans_eq z)

def expense (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := 1+accum V t/(4*m)

theorem expense_pos (hm : 0<m) (V : ℝ→ℂ) (ht : 0≤t) : 0<expense m V t := by
  have p:=accum_nn V ht
  unfold expense
  positivity

theorem y_budget (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    ‖y m V t‖^2≤expense m V t*flux m V t := by
  have p:=zero_lt_one.trans_le (flux_one hm v ht)
  have a:=aperture hm v ht
  rw [←mul_div_assoc,div_le_iff₀ p] at a
  rw [expense,add_mul,one_mul]
  have b : ‖y m V t‖^2=flux m V t+‖x m V t‖^2 := by simp [flux]
  rw [b,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm ..).trans_le a

end Flow

end UV.OpticalMoment

end

/-! Backward column from the empty onsite boundary. The sewing determinant is constant, including at coincident visits. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t : ℝ} {V : ℝ→ℂ}

def turn (T : ℝ) (V : ℝ→ℂ) (s : ℝ) := conj (V (T-s))

theorem turn_ct (T : ℝ) (v : Continuous V) : Continuous (turn T V) :=
  continuous_star.comp (v.comp (continuous_const.sub continuous_id))

def a (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := x m (turn T V) (T-s)
def b (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := y m (turn T V) (T-s)

theorem da (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (a m T V) (m*a m T V s-conj (V s)*b m T V s) s := by
  have h := (dx m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (a m T V)
    ((-(1:ℝ)) • (-(m:ℂ)*a m T V s+turn T V (T-s)*b m T V s)) s at h
  have e : turn T V (T-s)=conj (V s) := by rw [turn,sub_sub_cancel]
  rw [e,neg_one_smul,neg_add,neg_mul,neg_neg,←sub_eq_add_neg] at h
  exact h

theorem db (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (b m T V) (-V s*a m T V s-m*b m T V s) s := by
  have h := (dy m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (b m T V)
    ((-(1:ℝ)) • (conj (turn T V (T-s))*a m T V s+(m:ℂ)*b m T V s)) s at h
  have e : conj (turn T V (T-s))=V s := by rw [turn,sub_sub_cancel,starRingEnd_self_apply]
  rw [e,neg_one_smul,neg_add,←neg_mul,←sub_eq_add_neg] at h
  exact h

def wronskian (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) :=
  x m V s*a m T V s+y m V s*b m T V s

theorem dw (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (wronskian m T V) 0 s := by
  convert ((dx m v s).mul (da m T v s)).add ((dy m v s).mul (db m T v s)) using 1
  ring

theorem constant_w (m T : ℝ) (v : Continuous V) (s : ℝ) :
    wronskian m T V s=y m V T := by
  have e : wronskian m T V s=wronskian m T V T :=
    is_const_of_deriv_eq_zero (fun u=>(dw m T v u).differentiableAt)
      (fun u=>(dw m T v u).deriv) s T
  rw [e,wronskian,a,b,sub_self,x_zero _ (turn_ct T v),y_zero _ (turn_ct T v),
    mul_zero,mul_one,zero_add]

theorem W_ne (hm : 0<m) (v : Continuous V) (hT : 0≤T) :
    y m V T ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (separation hm v hT))

theorem cost_turn (T : ℝ) (V : ℝ→ℂ) : accum (turn T V) T=accum V T := by
  simp only [accum,turn,Complex.norm_conj]
  rw [intervalIntegral.integral_comp_sub_left (fun s=>‖V s‖^2),sub_self,sub_zero]

end Flow

end UV.OpticalMoment

end

/-! The time-inverted and forward columns keep one incoming normalization. Their Wronskian pays for the product of the two fluxes at any ordered pair of times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t s : ℝ} {V : ℝ→ℂ}

theorem cone_product {x y a b : ℂ} (h : ‖x‖≤‖y‖) (k : ‖a‖≤‖b‖) :
    (‖y‖^2-‖x‖^2)*(‖b‖^2-‖a‖^2) ≤ ‖x*a+y*b‖^2 := by
  have n:=sub_nonneg.mpr (mul_le_mul h k (norm_nonneg _) (norm_nonneg _))
  have p : ‖y‖*‖b‖-‖x‖*‖a‖ ≤ ‖x*a+y*b‖ := by
    have u:=norm_sub_norm_le (y*b) (-(x*a))
    rw [norm_neg,sub_neg_eq_add,norm_mul,norm_mul,add_comm] at u
    exact u
  refine le_trans ?_ (pow_le_pow_left₀ n p 2)
  nlinarith only [sq_nonneg (‖x‖*‖b‖-‖y‖*‖a‖)]

theorem separate_flux (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    flux m V s*flux m (turn T V) (T-t)≤‖y m V T‖^2 := by
  have w:=turn_ct T v
  have e:=flux_mono hm v hst
  have u:=zero_lt_one.trans_le (flux_one hm w (sub_nonneg.mpr ht))
  have h:=separation hm v (hs.trans hst)
  have k:=separation hm w (sub_nonneg.mpr ht)
  rw [←constant_w m T v t]
  exact (mul_le_mul_of_nonneg_right e u.le).trans (cone_product h.le k.le)

theorem incoming_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖y m V s‖^2≤expense m V T*flux m V s :=
  (y_budget hm v hs).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (accum_mono v ht) (by positivity)))
    (zero_le_one.trans (flux_one hm v hs)))

theorem outgoing_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖b m T V s‖^2≤expense m V T*flux m (turn T V) (T-s) := by
  have h := incoming_cap hm (turn_ct T v) (sub_nonneg.mpr ht) (sub_le_self T hs)
  rw [expense,cost_turn] at h
  exact h

theorem entry_limit (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖y m V s‖ * ‖b m T V t‖ / ‖y m V T‖ ≤ expense m V T := by
  have hT := (hs.trans hst).trans ht
  have p := expense_pos hm V hT
  have h := incoming_cap hm v hs (hst.trans ht)
  have k := outgoing_cap hm v (hs.trans hst) ht
  rw [div_le_iff₀ (norm_pos_iff.mpr (W_ne hm v hT))]
  have a : (‖y m V s‖ * ‖b m T V t‖)^2 ≤ (expense m V T * ‖y m V T‖)^2 := by
    rw [mul_pow,mul_pow]
    refine (mul_le_mul h k (sq_nonneg _) ((sq_nonneg _).trans h)).trans ?_
    rw [mul_mul_mul_comm,←sq]
    exact mul_le_mul_of_nonneg_left (separate_flux hm v hs hst ht) (sq_nonneg _)
  exact le_of_sq_le_sq a (by positivity)

end Flow

end UV.OpticalMoment

end

/-! The two one-sided Green values implement the onsite reference, with the upper slot propagated from the left and the lower slot from the right. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m T : ℝ) (V : ℝ→ℂ)

def incoming (i : Bool) (s : ℝ) := if i then y m V s else x m V s
def outgoing (i : Bool) (s : ℝ) := if i then -a m T V s else b m T V s
def incomingDual (j : Bool) (s : ℝ) := if j then -x m V s else y m V s
def outgoingDual (j : Bool) (s : ℝ) := if j then b m T V s else a m T V s

def past (i j : Bool) (t s : ℝ) := -incoming m V i t * outgoingDual m T V j s / y m V T
def future (i j : Bool) (t s : ℝ) := outgoing m T V i t * incomingDual m V j s / y m V T

def green (i j : Bool) (t s : ℝ) :=
  if s≤t then future m T V i j t s else past m T V i j t s

variable {m T V} {s t : ℝ}

theorem jump (hm : 0<m) (v : Continuous V) (hT : 0≤T) (i j : Bool) (t : ℝ) :
    future m T V i j t t - past m T V i j t t = if i=j then 1 else 0 := by
  unfold future past
  rw [←sub_div,div_eq_iff (W_ne hm v hT)]
  have w := constant_w m T v t
  unfold wronskian at w
  cases i <;> cases j <;>
    simp [outgoing,incoming,outgoingDual,incomingDual,←w] <;> ring

theorem boundary (m T : ℝ) (v : Continuous V) (j : Bool) (s : ℝ) :
    past m T V false j 0 s=0 ∧ future m T V true j T s=0 := by
  simp [past,future,incoming,outgoing,a,x_zero _ v,x_zero _ (turn_ct T v)]

theorem point_bound (hm : 0<m) (v : Continuous V) (hs : s∈Icc (0:ℝ) T)
    (ht : t∈Icc (0:ℝ) T) (i j : Bool) :
    ‖green m T V i j t s‖≤expense m V T := by
  have in1 (z : ℝ) (p : 0≤z) : ‖incoming m V i z‖≤‖y m V z‖ := by
    cases i
    · exact (separation hm v p).le
    · exact le_rfl
  have in2 (z : ℝ) (p : 0≤z) : ‖incomingDual m V j z‖≤‖y m V z‖ := by
    cases j
    · exact le_rfl
    · simpa [incomingDual] using (separation hm v p).le
  have out1 (z : ℝ) (p : z≤T) : ‖outgoing m T V i z‖≤‖b m T V z‖ := by
    cases i
    · exact le_rfl
    · simpa [outgoing,a,b] using (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
  have out2 (z : ℝ) (p : z≤T) : ‖outgoingDual m T V j z‖≤‖b m T V z‖ := by
    cases j
    · exact (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
    · exact le_rfl
  unfold green
  split
  next h =>
    rw [future,norm_div,norm_mul,mul_comm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in2 _ hs.1) (out1 _ ht.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v hs.1 h ht.2)
  next h =>
    rw [past,norm_div,norm_mul,norm_neg]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in1 _ ht.1) (out2 _ hs.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v ht.1 (le_of_not_ge h) hs.2)

end Flow

end UV.OpticalMoment

end

/-! The causal branch, coincident branch, and both propagating columns are measurable jointly in a varying potential and both vertex times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω : Type*} [MeasurableSpace Ω] (m T : ℝ)
    {V : Ω→ℝ→ℂ} {s t : Ω→ℝ}

theorem turn_m (v : Measurable (Function.uncurry V)) :
    Measurable (fun z : Ω × ℝ=>turn T (V z.1) z.2) :=
  continuous_star.measurable.comp (v.comp
    (measurable_fst.prodMk (measurable_const.sub measurable_snd)))

theorem x_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) : Measurable (fun a=>x m (V a) (s a)) :=
  ((series_m m v h).comp (measurable_id.prodMk hs)).fst

theorem y_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) : Measurable (fun a=>y m (V a) (s a)) :=
  ((series_m m v h).comp (measurable_id.prodMk hs)).snd

theorem in_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (i : Bool) :
    Measurable (fun a=>incoming m (V a) i (s a)) ∧
    Measurable (fun a=>incomingDual m (V a) i (s a)) := by
  cases i
  · exact ⟨x_m m v h hs,y_m m v h hs⟩
  · exact ⟨y_m m v h hs,(x_m m v h hs).neg⟩

theorem out_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (i : Bool) :
    Measurable (fun a=>outgoing m T (V a) i (s a)) ∧
    Measurable (fun a=>outgoingDual m T (V a) i (s a)) := by
  have f:=x_m m (V:=fun a=>turn T (V a)) (turn_m T v)
    (fun a=>turn_ct T (h a)) (show Measurable (fun a=>T-s a) from measurable_const.sub hs)
  have g:=y_m m (V:=fun a=>turn T (V a)) (turn_m T v)
    (fun a=>turn_ct T (h a)) (show Measurable (fun a=>T-s a) from measurable_const.sub hs)
  cases i
  · exact ⟨g,f⟩
  · exact ⟨f.neg,g⟩

theorem green_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (ht : Measurable t) (i j : Bool) :
    Measurable (fun a=>green m T (V a) i j (t a) (s a)) := by
  have d:=y_m m v h (s:=fun _=>T) measurable_const
  exact Measurable.ite (measurableSet_le hs ht)
    (((out_m m T v h ht i).1.mul (in_m m v h hs j).2).div d)
    (((in_m m v h ht i).1.neg.mul (out_m m T v h hs j).2).div d)

end Flow

end UV.OpticalMoment

end

