import UV.NeutralTipCellCoulombForm
import UV.NeutralTipHeatIncrement
import UV.NeutralTipContinuousPath
import UV.ContinueSeamClockLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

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

