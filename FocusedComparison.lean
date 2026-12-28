import UV.NeutralTipCellCoulombForm
import UV.NeutralTipHeatIncrement
import UV.NeutralTipContinuousPath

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
      adjoint_pair _ (neutral_friedrichs_heat_selfAdjoint t),Complex.add_re,Complex.re_ofReal_mul,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K]
    simp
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

open UV.NeutralTipCharge
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

abbrev law := quarticRadiusLaw neutralChargeDensity
local instance lawProb : IsProbabilityMeasure law := neutral_density_data.1
abbrev mode := neutralEigenfunction neutralFrequency
abbrev energy := neutralFrequency^2
def unitWave (r : ℝ) := r^2*neutralProfile r

theorem wave_read {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r=mode r/groundNormalizer := by
  unfold unitWave neutralProfile regularProfile groundNormalizer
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
    rw [UV.OpticalPairVolume.preparedWeight,ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul,unitWave]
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
  exact mul_le_mul_of_nonneg_right (h r) (norm_nonneg _)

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

theorem evolve_meas (ht : 0<t) (F : Test) : Measurable (evolve t F) := by
  letI := neutral_ground_kernel_markov ht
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
  change (mode r/groundNormalizer)*(exp (t*energy)*(neutralFriedrichsKernel t r s).re*
    mode s/mode r*F.f s)=_
  field_simp <;> ring

end UV.OpticalMoment

end

