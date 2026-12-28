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
  m := ((measurable_const.mul (clip_m P N)).exp).mul (evolve_meas ht F)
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
    Finset.measurable_sum _ fun i _ => measurable_const.mul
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
  exact (pair_le ..).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (chain_norm P hK cut ht h F n) (norm_nonneg _)))

end UV.OpticalMoment

end

/-! Uniform dyadic quadrature on the finite slab. The Markov chain indexes the path from the terminal time backwards. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {T : ℝ}
def tick (T : ℝ) (n : ℕ) := T/(2:ℝ)^n
def instant (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

theorem tick_pos (ht : 0<T) (n : ℕ) : 0<tick T n := div_pos ht (by positivity)
theorem tick_zero (T : ℝ) : Tendsto (tick T) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(2:ℝ)⁻¹)
    (by norm_num) (by norm_num)).const_mul T
  simpa only [tick,inv_pow,mul_zero,div_eq_mul_inv] using t

theorem edge (T : ℝ) (n : ℕ) :
    instant T n 0=T ∧ instant T n (2^n)=0 := by
  unfold instant
  push_cast
  constructor
  · simp
  · field_simp <;> ring

theorem spacing (T : ℝ) (n i : ℕ) :
    instant T n i-instant T n (i+1)=tick T n := by
  unfold instant tick
  push_cast
  ring

theorem cell (ht : 0<T) (n : ℕ) {i : ℕ} (hi : i<2^n) :
    instant T n (i+1) ≤ instant T n i ∧
      Icc (instant T n (i+1)) (instant T n i) ⊆ Icc 0 T := by
  have p := tick_pos ht n
  refine ⟨sub_nonneg.mp ((spacing T n i).symm ▸ p.le),Icc_subset_Icc ?_ ?_⟩
  · rw [instant,sub_nonneg,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact_mod_cast Nat.succ_le_of_lt hi
  · rw [instant]
    exact sub_le_self _ (by positivity)

def evaluate (T : ℝ) (f : ℝ→ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n),tick T n * f (instant T n (i+1))

theorem split_integral (ht : 0<T) {f : ℝ→ℝ} (cf : ContinuousOn f (Icc 0 T)) (n : ℕ) :
    (∫ v in (0:ℝ)..T,f v)=∑ i ∈ Finset.range (2^n),
      ∫ v in instant T n (i+1)..instant T n i,f v := by
  have s (i) (hi : i<2^n) : IntervalIntegrable f volume (instant T n i) (instant T n (i+1)) := by
    obtain ⟨a,b⟩ := cell ht n hi
    exact ((cf.mono b).intervalIntegrable_of_Icc a).symm
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=instant T n) s
  rw [(edge T n).1,(edge T n).2] at h
  rw [intervalIntegral.integral_symm,←h,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_symm ..).symm

end UV.OpticalMoment

end

/-! Convergence of every sample sum on a continuous surviving path. No independence or random time regularity is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {T δ ε : ℝ} {f : ℝ→ℝ}

theorem cell_error (ht : 0<T) (cf : ContinuousOn f (Icc 0 T))
    {n i : ℕ} (hi : i<2^n) (hn : tick T n<δ)
    (u : ∀ x∈Icc 0 T,∀ y∈Icc 0 T,dist x y<δ → dist (f x) (f y)<ε) :
    ‖tick T n*f (instant T n (i+1)) -
      ∫ v in instant T n (i+1)..instant T n i,f v‖ ≤ ε*tick T n := by
  obtain ⟨a,b⟩ := cell ht n hi
  let x := instant T n (i+1)
  let y := instant T n i
  have e : y-x=tick T n := spacing ..
  have c : (∫ _ in x..y,f x)=tick T n*f x := by rw [intervalIntegral.integral_const,e,smul_eq_mul]
  rw [←c,←intervalIntegral.integral_sub (intervalIntegrable_const)
    ((cf.mono b).intervalIntegrable_of_Icc a)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
    (congrArg (ε * ·) ((abs_of_nonneg (sub_nonneg.mpr a)).trans e))
  intro v hv
  rw [uIoc_of_le a] at hv
  have d : dist x v<δ := by
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
    exact (sub_le_sub hv.2 (le_refl x)).trans_lt (e.trans_lt hn)
  rw [←dist_eq_norm]
  exact (u _ (b (left_mem_Icc.mpr a)) _ (b (Ioc_subset_Icc_self hv)) d).le

theorem quad_limit (ht : 0<T) (cf : ContinuousOn f (Icc 0 T)) :
    Tendsto (evaluate T f) atTop (𝓝 (∫ v in (0:ℝ)..T,f v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε/(2*T)
  have pc : 0<c := by unfold c; positivity
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) c pc
  filter_upwards [(tick_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm,split_integral ht cf n,evaluate,←Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le ..)
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i hi =>
    cell_error ht cf (Finset.mem_range.mp hi) hn (fun x hx y hy => u x hx y hy))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have e : ((2^n:ℕ):ℝ)*(c*tick T n)=ε/2 := by
    dsimp only [c,tick]
    push_cast
    field_simp
  rw [e]
  exact half_lt_self hε

end UV.OpticalMoment

end

