import UV.NeutralTipComplexTransfer
import UV.NeutralTipCappedTransfer
import UV.NeutralTipRadialResolvent
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog
import Mathlib.MeasureTheory.Function.LpOrder

/-! Positivity of the exact free radial heat at fixed times. A positive
shifted resolvent gives a positive exponential approximation, and its
inverse-energy multiplier converges by the continuous functional calculus. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace Topology
open private UV.OpticalPairVolume.lift_coordinates from UV.NeutralTipComplexTransfer
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
open private UV.SeamResummed.positive_one_add_unit from UV.NeutralTipCappedTransfer

private abbrev Op := RadialL2→L[ℂ]RadialL2

/-- The closed cone of real nonnegative radial functions. -/
def radiallyNonnegative (f : RadialL2) := 0≤radialRealPart f ∧ radialImagPart f=0

theorem radial_nonnegative_closed : IsClosed {f : RadialL2 | radiallyNonnegative f} :=
  (isClosed_le continuous_const radialRealPart.continuous).inter
    (isClosed_eq radialImagPart.continuous continuous_const)

private theorem cone_add {f g : RadialL2} (hf : radiallyNonnegative f) (hg : radiallyNonnegative g) :
    radiallyNonnegative (f+g) := by
  exact ⟨by rw [map_add]; exact add_nonneg hf.1 hg.1,by rw [map_add,hf.2,hg.2,add_zero]⟩

private theorem cone_smul {c : ℝ} (hc : 0≤c) {f : RadialL2} (hf : radiallyNonnegative f) :
    radiallyNonnegative (c • f) := by
  refine ⟨?_,by rw [map_smul,hf.2,smul_zero]⟩
  rw [map_smul,←Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_smul c (radialRealPart f),(Lp.coeFn_nonneg _).2 hf.1] with r h1 h2
  rw [h1,Pi.smul_apply,smul_eq_mul]
  exact mul_nonneg hc h2

private theorem cone_zero : radiallyNonnegative 0 := by simp [radiallyNonnegative]

private def shiftMultiplier (a x : ℝ) := x/(1+a*x)

private def shiftedRadialInverse (a : ℝ) : Op := cfc (shiftMultiplier a) complexNeutralGreen

private theorem green_spectrum (x : ℝ) (hx : x∈spectrum ℝ complexNeutralGreen) : 0≤x :=
  spectrum_nonneg_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx

private theorem shift_cont {a : ℝ} (ha : 0≤a) :
    ContinuousOn (shiftMultiplier a) (spectrum ℝ complexNeutralGreen) := by
  unfold shiftMultiplier
  apply continuousOn_id.div (by fun_prop)
  exact fun x hx => (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha (green_spectrum x hx))).ne'

private theorem multiplier_shift_inverse {a : ℝ} (ha : 0≤a) :
    ((1:Op)+a • complexNeutralGreen)*shiftedRadialInverse a=complexNeutralGreen := by
  let g := fun x : ℝ => 1+a*x
  have cg : Continuous g := by dsimp [g]; fun_prop
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have e : cfc g complexNeutralGreen=(1:Op)+a • complexNeutralGreen := by
    unfold g
    rw [cfc_const_add (1:ℝ) (fun x => a*x) complexNeutralGreen (by fun_prop) sa,
      map_one,cfc_const_mul_id a _ sa]
  calc
    _ = cfc (fun x => g x * shiftMultiplier a x) complexNeutralGreen := by
      rw [←e,shiftedRadialInverse,cfc_mul g (shiftMultiplier a) complexNeutralGreen cg.continuousOn (shift_cont ha)]
    _ = cfc id complexNeutralGreen := by
      apply cfc_congr
      intro x hx
      change (1+a*x)*(x/(1+a*x))=x
      field_simp [(add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha (green_spectrum x hx))).ne']
    _ = _ := cfc_id' ℝ _ sa

private theorem shifted_inverse_preserves {a : ℝ} (ha : 0≤a) {f : RadialL2} (hf : radiallyNonnegative f) :
    radiallyNonnegative (shiftedRadialInverse a f) := by
  let f₀ := radialRealPart f
  let U := neutralVolterra
  let G := neutralRadialGreenOperator
  have f_eq : f=radialComplexLift f₀ := by
    rw [←radial_complex_decompose f,hf.2,map_zero,smul_zero,add_zero]
  obtain ⟨w,⟨weak,pos⟩,_⟩ := neutral_bounded_potential_resolvent (fun _ => a) measurable_const
    (C:=a) (.of_forall fun _ => (Real.norm_of_nonneg ha).le) (.of_forall fun _ => ha) f₀ ((Lp.coeFn_nonneg _).2 hf.1)
  let u := U w
  have energy : w=U.adjoint (f₀-a • u) := by
    apply ext_inner_right ℝ
    intro z
    rw [U.adjoint_inner_left,inner_sub_left,real_inner_smul_left]
    have ig : (∫ r,U w r*U z r ∂radialMeasure)=⟪u,U z⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by simp [RCLike.inner_apply,mul_comm,u]
    have eq : (∫ r,a*U w r*U z r ∂radialMeasure)=a*(∫ r,U w r*U z r ∂radialMeasure) := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    have q' := weak z
    change ⟪w,z⟫_ℝ+(∫ r,a*U w r*U z r ∂radialMeasure)=⟪f₀,U z⟫_ℝ at q'
    rw [eq] at q'
    rw [ig] at q'
    linarith only [q']
  have row : u+a • G u=G f₀ := by
    have t := congrArg U energy
    change u=G (f₀-a • u) at t
    rw [map_sub,map_smul] at t
    simpa only [add_comm] using (eq_add_of_sub_eq' t.symm).symm
  let A : Op := 1+a • complexNeutralGreen
  have unit : IsUnit A :=
    UV.SeamResummed.positive_one_add_unit _
      (smul_nonneg ha ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive))
  have eq : shiftedRadialInverse a f=radialComplexLift u := by
    apply ((ContinuousLinearMap.isUnit_iff_bijective.mp unit).1)
    have h := congrArg (fun B : Op => B f) (multiplier_shift_inverse ha)
    change A (shiftedRadialInverse a f)=complexNeutralGreen f at h
    rw [h,f_eq,complex_neutral_green_lift]
    change radialComplexLift (G f₀)=radialComplexLift u+a • complexNeutralGreen (radialComplexLift u)
    rw [complex_neutral_green_lift,←map_smul,←map_add]
    exact congrArg radialComplexLift row.symm
  rw [eq]
  exact ⟨(UV.OpticalPairVolume.lift_coordinates u).1.symm ▸ (Lp.coeFn_nonneg _).1 pos,
    (UV.OpticalPairVolume.lift_coordinates u).2⟩

private theorem positive_exponential (D : Op) (preserve : ∀ f : RadialL2, radiallyNonnegative f → radiallyNonnegative (D f))
    {f : RadialL2} (hf : radiallyNonnegative f) :
    radiallyNonnegative (NormedSpace.exp ℝ D f) := by
  have power (n : ℕ) : radiallyNonnegative ((D^n) f) := by
    induction n with
    | zero => simpa using hf
    | succ n ih => simpa only [pow_succ',ContinuousLinearMap.mul_apply] using preserve _ ih
  have lim := (ContinuousLinearMap.apply ℂ RadialL2 f).restrictScalars ℝ |>.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) D)
  apply radial_nonnegative_closed.mem_of_tendsto lim
  refine Eventually.of_forall fun S => ?_
  change radiallyNonnegative (∑ n ∈ S,((↑n.factorial:ℝ)⁻¹) • (D^n) f)
  induction S using Finset.induction_on with
  | empty => simpa using cone_zero
  | insert n S h hs =>
    rw [Finset.sum_insert h]
    exact cone_add (cone_smul (by positivity) (power n)) hs

private theorem shifted_heat_positive {a t : ℝ} (ha : 0<a) (ht : 0<t) {f : RadialL2}
    (hf : radiallyNonnegative f) :
    radiallyNonnegative (cfc (inverseHeat t) (complexNeutralGreen+a⁻¹ • (1:Op)) f) := by
  let D : Op := (a^2*t) • shiftedRadialInverse a
  let g := fun x : ℝ => x+a⁻¹
  let k := fun x : ℝ => (a^2*t)*shiftMultiplier a x
  let G := complexNeutralGreen
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have sg : ContinuousOn g (spectrum ℝ G) := by dsimp [g]; fun_prop
  have sk : ContinuousOn k (spectrum ℝ G) := continuousOn_const.mul (shift_cont ha.le)
  have gd : cfc g G=G+a⁻¹ • (1:Op) := by
    change cfc (fun x => id x+a⁻¹) G=G+a⁻¹ • (1:Op)
    rw [cfc_add (a:=G) id (fun _ => a⁻¹) continuousOn_id continuousOn_const,cfc_const _ G sa]
    change cfc (fun x : ℝ => x) G + _ = _
    rw [cfc_id' ℝ G sa,Algebra.algebraMap_eq_smul_one]
  have kd : cfc k G=D := by
    unfold k
    rw [cfc_const_mul _ _ _ (shift_cont ha.le)]
    rfl
  have cexp : ContinuousOn (fun x => exp (k x)) (spectrum ℝ G) :=
    continuous_exp.continuousOn.comp sk (mapsTo_image _ _)
  have t_eq : cfc (inverseHeat t) (G+a⁻¹ • (1:Op)) =
      exp (-(a*t)) • NormedSpace.exp ℝ D := by
    rw [←gd,←kd,←CFC.real_exp_eq_normedSpace_exp (cfc_predicate k G),
      ←cfc_comp' (inverseHeat t) g G ?_ sg,←cfc_comp' exp k G continuous_exp.continuousOn sk,
      ←cfc_const_mul _ _ _ cexp]
    · apply cfc_congr
      intro x hx
      have pos : 0<x+a⁻¹ := add_pos_of_nonneg_of_pos (green_spectrum _ hx) (inv_pos.mpr ha)
      dsimp only [Function.comp_apply,g,k]
      rw [inverseHeat_positive_energy pos ht,←exp_add]
      congr 1
      dsimp [shiftMultiplier]
      have den : 0<1+a*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (green_spectrum _ hx))
      have hax : 1+x*a≠0 := by rw [mul_comm x a]; exact den.ne'
      field_simp [ha.ne',pos.ne',den.ne',hax]
      ring_nf
      have eq := mul_inv_cancel₀ hax
      rw [add_mul,one_mul] at eq
      linarith only [eq]
    · exact (UV.SeamResummed.heat_diff t).continuous.continuousOn
  rw [t_eq,ContinuousLinearMap.smul_apply]
  apply cone_smul (exp_pos _).le
  apply positive_exponential _ _ hf
  intro z hz
  change radiallyNonnegative ((a^2*t) • shiftedRadialInverse a z)
  exact cone_smul (by positivity) (shifted_inverse_preserves ha.le hz)

set_option maxHeartbeats 600000 in
theorem neutral_friedrichs_heat_nonnegative {t : ℝ} (ht : 0<t) {f : RadialL2}
    (hf : radiallyNonnegative f) :
    radiallyNonnegative (neutralFriedrichsHeat t f) := by
  haveI : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
    have h1 := neutral_prepared_mode_unit
    rw [h,norm_zero] at h1
    norm_num at h1⟩⟩
  let a := fun n : ℕ => (n:ℝ)+1
  let G := complexNeutralGreen
  let R := fun n => G+(a n)⁻¹ • (1:Op)
  have trend : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := by
    exact ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      (fun n => by simp [a])
  have conv : Tendsto R atTop (𝓝 G) := by
    simpa only [zero_smul,add_zero] using ((trend.smul_const (1:Op)).const_add G)
  let S := Metric.closedBall (0:ℝ) (‖G‖+1)
  have nbd : ∀ᶠ n in atTop,‖R n‖<‖G‖+1 :=
    conv.norm.eventually_lt_const (lt_add_one ‖G‖)
  have cap : ∀ᶠ n in atTop,spectrum ℝ (R n)⊆S :=
    nbd.mono fun n hn =>
      (spectrum.subset_closedBall_norm (𝕜:=ℝ) (R n)).trans (Metric.closedBall_subset_closedBall hn.le)
  have ss : spectrum ℝ G⊆S :=
    (spectrum.subset_closedBall_norm (𝕜:=ℝ) G).trans (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one))
  have sa : IsSelfAdjoint G := complex_neutral_green_isPositive.isSelfAdjoint
  have self (n : ℕ) : IsSelfAdjoint (R n) := by
    change star (G+(a n)⁻¹ • (1:Op)) = G+(a n)⁻¹ • (1:Op)
    simp only [star_add,star_smul,star_trivial,star_one,sa.star_eq]
  have cfcLim : Tendsto (fun n => cfc (inverseHeat t) (R n)) atTop (𝓝 (cfc (inverseHeat t) G)) :=
    conv.cfc (isCompact_closedBall (0:ℝ) (‖G‖+1)) (inverseHeat t) cap (.of_forall self) ss sa
      (UV.SeamResummed.heat_diff t).continuous.continuousOn
  have applyLim : Tendsto (fun n => cfc (inverseHeat t) (R n) f) atTop (𝓝 (neutralFriedrichsHeat t f)) :=
    (ContinuousLinearMap.apply ℂ RadialL2 f).continuous.continuousAt.tendsto.comp cfcLim
  exact radial_nonnegative_closed.mem_of_tendsto applyLim
    (.of_forall fun n => shifted_heat_positive (a:=a n) (by dsimp [a]; positivity) ht hf)

end UV.OpticalPairVolume
