import UV.NeutralFinishGrid
import UV.NeutralFinishPaths

/-! Ground-state Feynman–Kac formula for the actual neutral cell,
including a bounded measurable radial test at the initial endpoint. -/
noncomputable section
namespace UV.OpticalPairVolume
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane
open MeasureTheory Real Set Filter
open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Topology
open private UV.SeamAngular.clockGrid UV.SeamAngular.mesh_zero from UV.ContinueSeamClockLimit
open private cap_transfer step_ctr step_mul from UV.NeutralFinishLimit
open private cap_continuous tilt tilt_nonpos tilt_limit tilt_small endpoint_grid_evaluation from UV.NeutralFinishPaths
open private readout readout_pair from UV.NeutralFinishGrid
open private apply_real_smul from UV.NeutralTipGridClock
open private cell_gauss_potential_measurable radialFormInverse radial_form_inverse_selfAdjoint
  cell_coulomb_form_positive from UV.NeutralTipCellCoulombForm
open private UV.NeutralTipMaxwell.lattice_coulomb_nonneg from UV.NeutralTipLattice
private abbrev Op := RadialL2→L[ℂ]RadialL2
private abbrev P := neutralFriedrichsHeat
private abbrev u := neutralPreparedMode
private abbrev E := neutralFrequency^2

private theorem tilt_measurable {V : ℝ→ℝ} (m : Measurable V) (h : ℝ) : Measurable (tilt V h) :=
  (measurable_const.max (measurable_const.min (measurable_const.sub (m.const_mul h)))).log

private def testedPath {T : ℝ} (H V : ℝ→ℝ) (n : ℕ) (p : RadialHistory T) :=
  H (p.val 0)*exp (UV.SeamAngular.clockGrid (tilt V) n p)

private theorem tested_data {T : ℝ} (H V : ℝ→ℝ) (mH : Measurable H) (m : Measurable V)
    {D : ℝ} (bH : ∀ r,H r∈Icc 0 D) (n : ℕ) :
    Measurable (@testedPath T H V n) ∧ ∀ p : RadialHistory T,testedPath H V n p ∈ Icc 0 D := by
  constructor
  · unfold testedPath UV.SeamAngular.clockGrid
    refine (mH.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable).mul
      (Measurable.exp (Finset.measurable_fun_sum _ ?_))
    exact fun i _ => (tilt_measurable m _).comp ((continuous_eval_const _).comp continuous_subtype_val).measurable
  intro p
  refine ⟨mul_nonneg (bH _).1 (exp_nonneg _), (mul_le_of_le_one_right (bH _).1 ?_).trans (bH _).2⟩
  exact exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ => tilt_nonpos ..)

private theorem grid_identity {T : ℝ} (ht : 0<T) (H V : ℝ→ℝ) (mH : Measurable H) (m : Measurable V)
    {D : ℝ} (bH : ∀ r,H r∈Icc 0 D) (v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (M : Op) (rep : ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r)
    (n : ℕ) (sm : ∀ r,T/2^n*V r∈Icc (0:ℝ) (1/2)) :
    (↑(∫ p,testedPath H V n p ∂neutralContinuousRadialLaw ht):ℂ) =
      (exp (T*E):ℂ)*⟪v,exp (T/2^n*E) • (P (T/2^n)*((1-(T/2^n) • M)*P (T/2^n))^(2^n:ℕ)) u⟫ := by
  let h := T/2^n
  have hh : 0<h := by unfold h; positivity
  have wr (f : RadialL2) : ∀ᵐ r ∂radialMeasure,(1-h • M : Op) f r=(exp (tilt V h r):ℂ)*f r := by
    filter_upwards [step_mul rep h f] with r hr
    have a : h*V r∈Icc (0:ℝ) (1/2) := sm r
    rw [hr,tilt_small a,exp_log (by linarith [a.2])]
  have init : ∀ᵐ r ∂radialMeasure,(exp (h*E) • P h u) r = ((r^2*UV.OpticalCurrentCone.neutralProfile r*1:ℝ):ℂ) := by
    have eq : exp (h*E) • P h u=u := by
      unfold u neutralPreparedMode P
      rw [apply_real_smul,neutral_ground_fixed_time hh,smul_comm,smul_smul (exp (h*E)) (exp (-(h*E))),
        ←exp_add,add_neg_cancel,exp_zero,one_smul]
    rw [eq]
    simpa only [mul_one] using neutral_prepared_mode_coe
  have q := readout_pair (tilt V) (tilt_measurable m) H mH bH hh
    (fun r => (tilt_nonpos V h r).trans zero_le_one) _ wr v hv (2^n)
    (f:=fun _ => 1) init measurable_const (fun _ => zero_le_one) (C:=1) (fun _ => le_rfl)
  simp only [readout,mul_one,Nat.cast_pow,Nat.cast_ofNat] at q
  have eq : (2:ℝ)^n*h=T := mul_div_cancel₀ _ (by positivity)
  rw [eq] at q
  obtain ⟨me,bd⟩ := tested_data (T:=T) H V mH m bH n
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun p => (bd p).1) me.aestronglyMeasurable]
  unfold testedPath
  rw [endpoint_grid_evaluation H mH (tilt V) (tilt_measurable m) ht n]
  exact q

private theorem bounded_endpoint_fk {T : ℝ} (ht : 0<T) (H V : ℝ→ℝ) (mH : Measurable H) (m : Measurable V)
    {D C : ℝ} (bH : ∀ r,H r∈Icc 0 D) (bd : ∀ r,V r∈Icc 0 C)
    (v : RadialL2) (hv : ∀ᵐ r ∂radialMeasure,v r=(H r:ℂ)*u r)
    (M : Op) (rep : ∀ f : RadialL2, ∀ᵐ r ∂radialMeasure,M f r=(V r:ℂ)*f r)
    (R : Op) (hr : 0≤R) (rel : complexNeutralGreen*(1-M*R)=R)
    (cv : ∀ p : RadialHistory T,ContinuousOn (fun s => V (p.val s)) (Icc 0 T)) :
    ⟪v,cfc (inverseHeat T) R u⟫ =
      (exp (-(T*E)):ℂ) * ↑(∫ p,H (p.val 0)*exp (-neutralRadialOccupation V p)
        ∂neutralContinuousRadialLaw ht) := by
  let μ := neutralContinuousRadialLaw ht
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability ht
  have sm : Tendsto (fun n : ℕ => T/n*C) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat T).mul_const C
  have ctr : ∀ᶠ n : ℕ in atTop, ‖(1-(T/n) • M)*P (T/n)‖≤1 := by
    filter_upwards [sm.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)] with n hn pn
    have p := div_pos ht (Nat.cast_pos (α:=ℝ) |>.mpr pn)
    apply step_ctr rep p
    exact .of_forall fun r => ⟨mul_nonneg p.le (bd r).1,
      (mul_le_mul_of_nonneg_left (bd r).2 p.le).trans hn.le⟩
  have pw := (neutral_radial_split_vacuum ht hr rel ctr).comp
    (tendsto_atTop_mono (fun n : ℕ => (Nat.lt_two_pow_self (n:=n)).le) tendsto_id)
  let h (n : ℕ) := T/2^n
  have pw' : Tendsto (fun n : ℕ => (P (h n)*((1-(h n) • M)*P (h n))^(2^n:ℕ)) u) atTop
      (𝓝 (cfc (inverseHeat T) R u)) := by
    simpa only [Function.comp_def,Nat.cast_pow,Nat.cast_ofNat] using pw
  have ez : Tendsto (fun n => exp (h n*E)) atTop (𝓝 1) := by
    simpa only [zero_mul,exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp ((UV.SeamAngular.mesh_zero T).mul_const E))
  have lhs := ((innerSL ℂ v).continuous.continuousAt.tendsto.comp (ez.smul pw')).const_mul (exp (T*E):ℂ)
  rw [one_smul] at lhs
  have rhs : Tendsto (fun n => ∫ p,testedPath H V n p ∂μ) atTop
      (𝓝 (∫ p,H (p.val 0)*exp (-neutralRadialOccupation V p) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => D)
    · exact fun n => (tested_data H V mH m bH n).1.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact .of_forall fun p => by
        have q := (tested_data H V mH m bH n).2 p
        rw [Real.norm_of_nonneg q.1]
        exact q.2
    exact .of_forall fun p => (Real.continuous_exp.continuousAt.tendsto.comp (tilt_limit ht bd p (cv p))).const_mul (H (p.val 0))
  have smooth := Complex.continuous_ofReal.continuousAt.tendsto.comp rhs
  have agree : (exp (T*E):ℂ)*⟪v,cfc (inverseHeat T) R u⟫ =
      ↑(∫ p,H (p.val 0)*exp (-neutralRadialOccupation V p) ∂μ) := by
    apply tendsto_nhds_unique _ smooth
    apply lhs.congr'
    have small : Tendsto (fun n => h n*C) atTop (𝓝 0) := by
      simpa using (UV.SeamAngular.mesh_zero T).mul_const C
    filter_upwards [small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
    apply (grid_identity ht H V mH m bH v hv M rep n ?_).symm
    have p : 0≤h n := by unfold h; positivity
    exact fun r => ⟨mul_nonneg p (bd r).1,(mul_le_mul_of_nonneg_left (bd r).2 p).trans hn.le⟩
  rw [←agree,←mul_assoc,←Complex.ofReal_mul,←exp_add,neg_add_cancel,exp_zero,Complex.ofReal_one,one_mul]

/-- The physical oblique-cell Coulomb heat on the closed radial energy
domain has this stationary Feynman–Kac representation. The endpoint
is the start of the post-hop interval, and the test may be merely
bounded, measurable and nonnegative. -/
theorem neutral_cell_radial_fk {t : ℝ} (ht : 0<t) (b : CellBasis) (z : Spatial) (e : ℝ)
    (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (cap : ∀ r,f r∈Icc 0 C) (v : RadialL2)
    (hv : ∀ᵐ r ∂radialMeasure,v r=(f r:ℂ)*neutralPreparedMode r) :
    ⟪neutralPreparedMode,neutralCellCoulombHeat b z e t v⟫ =
      (exp (-(t*neutralFrequency^2)):ℂ) *
      ↑(∫ p,f (p.val 0)*exp (-(e^2*neutralRadialOccupation (neutralCellGaussPotential b z) p))
        ∂neutralContinuousRadialLaw ht) := by
  let μ := neutralContinuousRadialLaw ht
  letI : IsProbabilityMeasure μ := neutral_continuous_radial_probability ht
  let F := fun p : RadialHistory t => (exp (-(t*E)):ℂ)*(f (p.val 0):ℂ)
  have hi : Integrable F μ := by
    apply Integrable.const_mul
    have m : Measurable (fun p : RadialHistory t => f (p.val 0)) :=
      mf.comp ((continuous_eval_const _).comp continuous_subtype_val).measurable
    exact Integrable.of_bound (C:=C) (Complex.measurable_ofReal.comp m).aestronglyMeasurable
      (.of_forall fun p => by rw [Complex.norm_real,Real.norm_of_nonneg (cap _).1];exact (cap _).2)
  have eq (V : ℝ→ℝ) :
      (∫ p,F p*(exp (-(e^2*neutralRadialOccupation V p)):ℂ) ∂μ) =
        (exp (-(t*E)):ℂ)*↑(∫ p,f (p.val 0)*exp (-(e^2*neutralRadialOccupation V p)) ∂μ) := by
    rw [←integral_complex_ofReal,←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by simp only [F,Complex.ofReal_mul,mul_assoc]
  have full : ⟪v,neutralCellCoulombHeat b z e t u⟫ =
      (exp (-(t*E)):ℂ)*↑(∫ p,f (p.val 0)*exp (-(e^2*neutralRadialOccupation
        (neutralCellGaussPotential b z) p)) ∂μ) := by
    rw [←eq]
    apply neutral_cell_radial_fk_remove_cap ht.le b z e μ F hi
    intro N
    rw [eq]
    let V := fun r => min (neutralCellGaussPotential b z r) (N:ℝ)
    let W := fun r => e^2*V r
    have m : Measurable W := ((cell_gauss_potential_measurable b z).min measurable_const).const_mul _
    have bd (r) : W r∈Icc 0 (e^2*N) := by
      have nn : 0≤neutralCellGaussPotential b z r := div_nonneg
        (tsum_nonneg (UV.NeutralTipMaxwell.lattice_coulomb_nonneg _ _ _)) (box_volume_pos b).le
      exact ⟨mul_nonneg (sq_nonneg _) (le_min nn (Nat.cast_nonneg _)),
        mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)⟩
    obtain ⟨M,rep,hr,rel⟩ := cap_transfer b z e N
    have lim := bounded_endpoint_fk ht f W mf m cap bd v hv M rep _ hr rel
      (fun p => continuousOn_const.mul (continuous_min.comp_continuousOn ((cap_continuous ht b z p).prodMk continuousOn_const)))
    rw [neutralCellCappedCoulombHeat,lim]
    congr 2
    apply integral_congr_ae
    exact .of_forall fun p => by
      dsimp only
      rw [show neutralRadialOccupation W p=e^2*neutralRadialOccupation V p by
        unfold neutralRadialOccupation W;rw [intervalIntegral.integral_const_mul]]
  have sa : (neutralCellCoulombHeat b z e t).adjoint=neutralCellCoulombHeat b z e t :=
    (show IsSelfAdjoint (neutralCellCoulombHeat b z e t) from cfc_predicate _ _).star_eq
  have final := congrArg (fun w : ℂ => conj w) full
  dsimp only at final
  rw [inner_conj_symm,←(neutralCellCoulombHeat b z e t).adjoint_inner_right,sa,
    map_mul,Complex.conj_ofReal,Complex.conj_ofReal] at final
  exact final
end UV.OpticalPairVolume
