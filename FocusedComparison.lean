import UV.NeutralTipPositiveHeat
import UV.NeutralTipHeatIncrement
import UV.NeutralTipContinuousPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exponential tilts act on the closed neutral form, including the singular endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.multiplied_memLp UV.OpticalPairVolume.radialMultiplier
  UV.OpticalPairVolume.radial_multiplier_pair from UV.NeutralTipRadialResolvent

theorem open_interval : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

theorem exp_cap (b : ℝ) : ∀ᵐ r ∂radialMeasure, ‖exp (b*r)‖ ≤ exp |b| := by
  filter_upwards [open_interval] with r hr
  rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) hr.1.le).trans
    (mul_le_of_le_one_right (abs_nonneg _) hr.2.le)

def tilt (b : ℝ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  UV.OpticalPairVolume.radialMultiplier (fun r => exp (b*r)) (by fun_prop) (exp_cap b)

theorem tilt_ae (b : ℝ) (v : RealRadialL2) :
    (tilt b v : ℝ → ℝ) =ᵐ[radialMeasure] fun r => exp (b*r)*v r :=
  (UV.OpticalPairVolume.multiplied_memLp (fun r => exp (b*r)) (by fun_prop) (exp_cap b) v).coeFn_toLp

theorem tilt_pair (b c : ℝ) (f g : RealRadialL2) :
    ⟪tilt b f,tilt c g⟫_ℝ = ⟪tilt (b+c) f,g⟫_ℝ := by
  unfold tilt
  rw [UV.OpticalPairVolume.radial_multiplier_pair,UV.OpticalPairVolume.radial_multiplier_pair]
  apply integral_congr_ae
  filter_upwards [tilt_ae c g] with r h
  change exp (b*r)*f r*tilt c g r=_
  rw [h,add_mul,exp_add]
  ring

theorem tilt_zero (v : RealRadialL2) : tilt 0 v=v := by
  apply Lp.ext
  filter_upwards [tilt_ae 0 v] with r h
  simp only [h,zero_mul,exp_zero,one_mul]

theorem tilt_inverse (b : ℝ) (v : RealRadialL2) : tilt b (tilt (-b) v)=v := by
  apply Lp.ext
  filter_upwards [tilt_ae b (tilt (-b) v),tilt_ae (-b) v] with r h k
  rw [h,k,←mul_assoc,←exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul]

theorem tilt_volterra (b : ℝ) (v : RealRadialL2) :
    neutralVolterra (tilt b v - b • tilt b (neutralVolterra v))=tilt b (neutralVolterra v) := by
  let S := {p : RealRadialL2 × RealRadialL2 | neutralVolterra (tilt b p.2 - b • tilt b p.1)=tilt b p.1}
  have closed : IsClosed S := isClosed_eq
    (neutralVolterra.continuous.comp (((tilt b).continuous.comp continuous_snd).sub
      (((tilt b).continuous.comp continuous_fst).const_smul b)))
    ((tilt b).continuous.comp continuous_fst)
  have graph : (neutralVolterra v,v) ∈ range (fun w : RealRadialL2 => (neutralVolterra w,w)) := ⟨v,rfl⟩
  rw [←neutral_friedrichs_form_graph] at graph
  suffices (neutralVolterra v,v) ∈ S from this
  refine closure_minimal ?_ closed graph
  rintro _ ⟨ψ,h,sp,rfl⟩
  let u := regularRadial (fun r => r^2*ψ r) ((continuous_id.pow 2).mul h.continuous)
  let w := neutralEnergyCoordinate ψ h
  let f := fun r => exp (b*r)*ψ r
  let d := fun r => (exp (b*r)*b)*ψ r + exp (b*r)*deriv ψ r
  have df (r : ℝ) : HasDerivAt f (d r) r := by
    have db : HasDerivAt (fun x : ℝ => b*x) b r := by simpa using (hasDerivAt_id' r).const_mul b
    exact db.exp.mul (h.differentiable (by simp) r).hasDerivAt
  have cd : Continuous d := by
    have e := ((contDiff_infty_iff_deriv.mp h).2).continuous
    have j := h.continuous
    dsimp [d]
    fun_prop
  have wall : ψ 1=0 := image_eq_zero_of_notMem_tsupport (fun hx => (lt_irrefl _ (sp hx).2))
  have recon := neutral_volterra_reconstruct df cd (by simp [f,wall])
  change neutralVolterra (tilt b w - b • tilt b u) = tilt b u
  have hu := regularRadial_coe (fun r => r^2*ψ r) ((continuous_id.pow 2).mul h.continuous)
  have dh := (contDiff_infty_iff_deriv.mp h).2.continuous
  have hw := regularRadial_coe (fun r => -(r^2*deriv ψ r)) (by fun_prop)
  have e : tilt b w - b • tilt b u=regularRadial (fun t => -(t^2*d t)) (by fun_prop) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (tilt b w) (b • tilt b u),Lp.coeFn_smul b (tilt b u),
      tilt_ae b w,tilt_ae b u,hu,hw,regularRadial_coe (fun t => -(t^2*d t)) (by fun_prop)]
      with r h₁ h₂ h₃ h₄ h₅ h₆ h₇
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄,
      show u r=_ from h₅,show w r=_ from h₆,h₇]
    dsimp [d]
    ring
  rw [e,recon]
  apply Lp.ext
  have cf := continuous_iff_continuousAt.mpr fun r => (df r).continuousAt
  filter_upwards [regularRadial_coe (fun r => r^2*f r) ((continuous_id.pow 2).mul cf), tilt_ae b u,hu]
    with r h₁ h₂ h₃
  rw [h₁,h₂,show u r=_ from h₃]
  dsimp [f]
  ring

end UV.BandExchange

end

/-! Shifted inverse estimates from a complete square in the Friedrichs energy coordinate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.lift_coordinates UV.OpticalPairVolume.mul_I_coordinates from UV.NeutralTipComplexTransfer
open private UV.OpticalPairVolume.shiftedRadialInverse UV.OpticalPairVolume.multiplier_shift_inverse from UV.NeutralTipPositiveHeat

theorem green_real (f : RadialL2) :
    radialRealPart (complexNeutralGreen f)=neutralRadialGreenOperator (radialRealPart f) := by
  conv_lhs => rw [←radial_complex_decompose f]
  rw [map_add,map_smul,complex_neutral_green_lift,complex_neutral_green_lift,map_add,
    (UV.OpticalPairVolume.lift_coordinates _).1,(UV.OpticalPairVolume.mul_I_coordinates _).1,
    (UV.OpticalPairVolume.lift_coordinates _).2,neg_zero,add_zero]

theorem tilt_energy (b : ℝ) (g : RealRadialL2) :
    -(b^2*‖tilt b (neutralRadialGreenOperator g)‖^2) ≤
      ⟪tilt b (neutralRadialGreenOperator g),tilt b g⟫_ℝ := by
  let U := neutralVolterra
  let v := U.adjoint g
  let u := U v
  have e : ⟪tilt b u,tilt b g⟫_ℝ =
      ⟪tilt b v,tilt b v⟫_ℝ - (b+b)*⟪tilt b u,tilt b v⟫_ℝ := by
    rw [tilt_pair,tilt_pair,tilt_pair]
    rw [show tilt (b+b) u=U (tilt (b+b) v - (b+b) • tilt (b+b) u) from (tilt_volterra (b+b) v).symm,
      ←U.adjoint_inner_right,inner_sub_left,real_inner_smul_left]
    rfl
  change -(b^2*‖tilt b u‖^2) ≤ ⟪tilt b u,tilt b g⟫_ℝ
  rw [e,real_inner_self_eq_norm_sq]
  have pos := sq_nonneg ‖tilt b v - b • tilt b u‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs] at pos
  linarith only [pos]

abbrev SpectralOp := RadialL2→L[ℂ]RadialL2
def shifted (a : ℝ) : SpectralOp := UV.OpticalPairVolume.shiftedRadialInverse a

theorem tilt_shift {b a : ℝ} (ha : b^2<a) (f : RadialL2) :
    ‖tilt b (radialRealPart (shifted a f))‖ ≤ (a-b^2)⁻¹ * ‖tilt b (radialRealPart f)‖ := by
  let u := radialRealPart (shifted a f)
  let g := radialRealPart f
  have row : u=neutralRadialGreenOperator (g-a • u) := by
    have e := congrArg (fun B : SpectralOp => radialRealPart (B f))
      (UV.OpticalPairVolume.multiplier_shift_inverse ((sq_nonneg b).trans ha.le))
    change radialRealPart (shifted a f + a • complexNeutralGreen (shifted a f)) =
      radialRealPart (complexNeutralGreen f) at e
    rw [map_add,map_smul,green_real,green_real] at e
    rw [map_sub,map_smul]
    exact eq_sub_of_add_eq e
  have h := tilt_energy b (g-a • u)
  rw [←row,map_sub,map_smul,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at h
  change ‖tilt b u‖ ≤ (a-b^2)⁻¹ * ‖tilt b g‖
  rw [le_inv_mul_iff₀ (sub_pos.mpr ha)]
  rcases (norm_nonneg (tilt b u)).eq_or_lt with z|pos
  · rw [←z,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ pos
  exact le_trans (b:=⟪tilt b u,tilt b g⟫_ℝ) (by linarith only [h]) (real_inner_le_norm ..)

end UV.BandExchange

end

/-! Uniform tilted estimate for each shifted heat. The shift provides a bounded generator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.shiftedRadialInverse UV.OpticalPairVolume.shiftMultiplier
  UV.OpticalPairVolume.green_spectrum UV.OpticalPairVolume.shift_cont from UV.NeutralTipPositiveHeat
open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

theorem shift_formula {a t : ℝ} (ha : 0<a) (ht : 0<t) :
    cfc (inverseHeat t) (complexNeutralGreen+a⁻¹ • (1:SpectralOp)) =
      exp (-(a*t)) • NormedSpace.exp ℝ ((a^2*t) • shifted a) := by
  let D : SpectralOp := (a^2*t) • UV.OpticalPairVolume.shiftedRadialInverse a
  let g := fun x : ℝ => x+a⁻¹
  let k := fun x : ℝ => (a^2*t)*UV.OpticalPairVolume.shiftMultiplier a x
  let G := complexNeutralGreen
  have sa := complex_neutral_green_isPositive.isSelfAdjoint
  have sg : ContinuousOn g (spectrum ℝ G) := by dsimp [g]; fun_prop
  have sk : ContinuousOn k (spectrum ℝ G) := continuousOn_const.mul (UV.OpticalPairVolume.shift_cont ha.le)
  have gd : cfc g G=G+a⁻¹ • (1:SpectralOp) := by
    change cfc (fun x => id x+a⁻¹) G=G+a⁻¹ • (1:SpectralOp)
    rw [cfc_add (a:=G) id (fun _ => a⁻¹) continuousOn_id continuousOn_const,cfc_const _ G sa]
    change cfc (fun x : ℝ => x) G + _ = _
    rw [cfc_id' ℝ G sa,Algebra.algebraMap_eq_smul_one]
  have kd : cfc k G=D := by
    unfold k
    rw [cfc_const_mul _ _ _ (UV.OpticalPairVolume.shift_cont ha.le)]
    rfl
  have cexp : ContinuousOn (fun x => exp (k x)) (spectrum ℝ G) :=
    continuous_exp.continuousOn.comp sk (mapsTo_image _ _)
  have t_eq : cfc (inverseHeat t) (G+a⁻¹ • (1:SpectralOp)) =
      exp (-(a*t)) • NormedSpace.exp ℝ D := by
    rw [←gd,←kd,←CFC.real_exp_eq_normedSpace_exp (cfc_predicate k G),
      ←cfc_comp' (inverseHeat t) g G ?_ sg,←cfc_comp' exp k G continuous_exp.continuousOn sk,
      ←cfc_const_mul _ _ _ cexp]
    · apply cfc_congr
      intro x hx
      have pos : 0<x+a⁻¹ := add_pos_of_nonneg_of_pos (UV.OpticalPairVolume.green_spectrum _ hx) (inv_pos.mpr ha)
      dsimp only [Function.comp_apply,g,k]
      rw [inverseHeat_positive_energy pos ht,←exp_add]
      congr 1
      dsimp [UV.OpticalPairVolume.shiftMultiplier]
      have den : 0<1+a*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le (UV.OpticalPairVolume.green_spectrum _ hx))
      have hax : 1+x*a≠0 := by rw [mul_comm x a]; exact den.ne'
      field_simp [ha.ne',pos.ne',den.ne',hax]
      ring_nf
      have eq := mul_inv_cancel₀ hax
      rw [add_mul,one_mul] at eq
      linarith only [eq]
    · exact (UV.SeamResummed.heat_diff t).continuous.continuousOn
  exact t_eq

theorem tilt_exponential (D : SpectralOp) (b c : ℝ)
    (bd : ∀ f, ‖tilt b (radialRealPart (D f))‖ ≤ c*‖tilt b (radialRealPart f)‖)
    (hc : 0≤c) (f : RadialL2) :
    ‖tilt b (radialRealPart (NormedSpace.exp ℝ D f))‖ ≤ exp c*‖tilt b (radialRealPart f)‖ := by
  let P := (tilt b).comp radialRealPart
  have power (n : ℕ) : ‖P ((D^n) f)‖ ≤ c^n*‖P f‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,mul_assoc]
      exact (bd _).trans (mul_le_mul_of_nonneg_left ih hc)
  have lim := (ContinuousLinearMap.apply ℂ RadialL2 f).restrictScalars ℝ |>.hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) D)
  have num := P.hasSum lim
  have den := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) c).mul_right ‖P f‖
  rw [←Real.exp_eq_exp_ℝ] at den
  apply le_of_tendsto_of_tendsto' (show Tendsto _ _ _ from num).norm den
  intro s
  change ‖∑ n ∈ s, P ((↑n.factorial:ℝ)⁻¹ • (D^n) f)‖ ≤
    ∑ n ∈ s, ((↑n.factorial:ℝ)⁻¹ • c^n)*‖P f‖
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro n _
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power n) (by positivity)

end UV.BandExchange

end

/-! A uniform quadratic tilt cost for the physical neutral heat, with no regularity assumption on the process. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation

theorem shifted_bound {a t : ℝ} (b : ℝ) (ha : 2*b^2<a) (ht : 0<t) (f : RadialL2) :
    ‖tilt b (radialRealPart (cfc (inverseHeat t) (complexNeutralGreen+a⁻¹ • (1:SpectralOp)) f))‖ ≤
      exp (2*b^2*t)*‖tilt b (radialRealPart f)‖ := by
  have h : b^2<a := by linarith [sq_nonneg b]
  have pa := (sq_nonneg b).trans_lt h
  have ha' := sub_pos.mpr h
  let c := a^2*t * (a-b^2)⁻¹
  have pos : 0≤c := by dsimp [c]; positivity
  have bd : -(a*t)+c ≤ 2*b^2*t := by
    dsimp [c]
    rw [←div_eq_mul_inv,←le_sub_iff_add_le',div_le_iff₀ ha']
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg b) ht.le) (sub_nonneg.mpr ha.le)]
  rw [shift_formula pa ht,ContinuousLinearMap.smul_apply,map_smul,map_smul,norm_smul,
    Real.norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ exp (-(a*t)) * (exp c*‖tilt b (radialRealPart f)‖) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply tilt_exponential _ _ _ _ pos f
      intro g
      rw [ContinuousLinearMap.smul_apply,map_smul,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
      dsimp [c]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (tilt_shift h g) (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr bd) (norm_nonneg _)

theorem davies_heat {t : ℝ} (ht : 0<t) (b : ℝ) (f : RadialL2) :
    ‖tilt b (radialRealPart (neutralFriedrichsHeat t f))‖ ≤ exp (2*b^2*t)*‖tilt b (radialRealPart f)‖ := by
  haveI : Nontrivial RadialL2 := ⟨⟨neutralPreparedMode,0,fun h => by
    have h1 := neutral_prepared_mode_unit
    rw [h,norm_zero] at h1
    norm_num at h1⟩⟩
  let a := fun n : ℕ => (n:ℝ)+1
  let G := complexNeutralGreen
  let R := fun n => G+(a n)⁻¹ • (1:SpectralOp)
  have trend : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0) := by
    exact ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      (fun n => by simp [a])
  have conv : Tendsto R atTop (𝓝 G) := by
    simpa only [zero_smul,add_zero] using ((trend.smul_const (1:SpectralOp)).const_add G)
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
    change star (G+(a n)⁻¹ • (1:SpectralOp)) = G+(a n)⁻¹ • (1:SpectralOp)
    simp only [star_add,star_smul,star_trivial,star_one,sa.star_eq]
  have cfcLim : Tendsto (fun n => cfc (inverseHeat t) (R n)) atTop (𝓝 (cfc (inverseHeat t) G)) :=
    conv.cfc (isCompact_closedBall (0:ℝ) (‖G‖+1)) (inverseHeat t) cap (.of_forall self) ss sa
      (UV.SeamResummed.heat_diff t).continuous.continuousOn
  have applyLim : Tendsto (fun n => cfc (inverseHeat t) (R n) f) atTop (𝓝 (neutralFriedrichsHeat t f)) :=
    (ContinuousLinearMap.apply ℂ RadialL2 f).continuous.continuousAt.tendsto.comp cfcLim
  have top : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.atTop_add_const_right 1
  apply le_of_tendsto (((tilt b).continuous.continuousAt.tendsto.comp
    (radialRealPart.continuous.continuousAt.tendsto.comp applyLim)).norm)
  exact (top.eventually (eventually_gt_atTop (2*b^2))).mono fun n hn => shifted_bound b hn ht f

end UV.BandExchange

end

/-! Read both exponential marks in the exact normalized two-time ground law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge UV.OpticalCurrentCone ProbabilityTheory
open scoped ENNReal
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.preparedWeight
  UV.OpticalPairVolume.prepared_weight_measurable UV.OpticalPairVolume.density_row
  UV.OpticalPairVolume.measurable_density_row UV.OpticalPairVolume.transition_density_ae
  UV.OpticalPairVolume.heat_kernel_integrable_mul from UV.NeutralTipGroundKernel
open private UV.OpticalPairVolume.pair_interior UV.OpticalPairVolume.prepared_density
  UV.OpticalPairVolume.Z from UV.NeutralTipHeatIncrement
open private UV.OpticalPairVolume.lift_coordinates from UV.NeutralTipComplexTransfer

abbrev groundU := neutralEigenfunction neutralFrequency
abbrev groundE := neutralFrequency^2
def normSq := UV.OpticalPairVolume.Z
def expWave (b r : ℝ) := exp (b*r)*groundU r
def expLift (b : ℝ) := radialComplexLift (tilt b neutralRegularMode)

theorem normSq_nonneg : 0≤normSq := sq_nonneg _

theorem wave_value (b : ℝ) : (expLift b : ℝ → ℂ) =ᵐ[radialMeasure] fun r => (expWave b r:ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (tilt b neutralRegularMode),tilt_ae b neutralRegularMode,
    regularRadial_coe groundU (continuous_neutral_eigenfunction _)] with r h k g
  refine h.trans (congrArg Complex.ofReal ?_)
  rw [k,show neutralRegularMode r=_ from g]
  rfl

theorem exp_integrable {t : ℝ} (ht : 0<t) (b : ℝ) :
    Integrable (fun x : ℝ×ℝ => exp (b*(x.1-x.2))) (neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  apply Integrable.of_bound (C:=exp |b|) (by fun_prop)
  filter_upwards [UV.OpticalPairVolume.pair_interior t] with x hx
  rw [Real.norm_of_nonneg (exp_pos _).le,Real.exp_le_exp]
  have le : |x.1-x.2|≤1 := abs_le.mpr (by constructor <;> linarith only [hx.1.1,hx.2.1,hx.1.2,hx.2.2])
  exact (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_of_le_one_right (abs_nonneg _) le))

theorem heat_row {t : ℝ} (ht : 0<t) (b : ℝ) :
    ∀ᵐ r ∂radialMeasure, radialRealPart (neutralFriedrichsHeat t (expLift b)) r =
      ∫ s,(neutralFriedrichsKernel t r s).re*expWave b s ∂radialMeasure := by
  let v := expLift b
  filter_upwards [neutral_friedrichs_kernel_action ht v,
    Complex.reCLM.coeFn_compLpL (neutralFriedrichsHeat t v)] with r hr h
  rw [show radialRealPart (neutralFriedrichsHeat t (expLift b)) r=(neutralFriedrichsHeat t v r).re from h,
    hr,←RCLike.re_eq_complex_re,←integral_re (UV.OpticalPairVolume.heat_kernel_integrable_mul t r v)]
  apply integral_congr_ae
  filter_upwards [wave_value b] with s hv
  rw [show v s=(expWave b s:ℂ) from hv,RCLike.re_eq_complex_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem row_exp {t r : ℝ} (ht : 0<t) (hr : r∈Ioo (0:ℝ) 1) (b : ℝ) :
    (∫ s,exp (b*s) ∂neutralGroundKernel t r)=
      (exp (t*groundE)/groundU r)*(∫ s,(neutralFriedrichsKernel t r s).re*expWave b s ∂radialMeasure) := by
  rw [UV.OpticalPairVolume.density_row t hr,integral_withDensity_eq_integral_toReal_smul
    (UV.OpticalPairVolume.measurable_density_row t r) ((UV.OpticalPairVolume.transition_density_ae t hr).mono
      fun s hs => hs ▸ ENNReal.ofReal_lt_top) _,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.transition_density_ae t hr,open_interval] with s hw hs
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul]
  unfold neutralGroundTransition expWave
  dsimp only [groundU,groundE]
  ring

theorem ground_pair_read {t : ℝ} (ht : 0<t) (b : ℝ) :
    (∫ x,exp (b*(x.1-x.2)) ∂neutralGroundPairLaw t) =
      exp (t*groundE)/normSq * ⟪tilt b neutralRegularMode,
        radialRealPart (neutralFriedrichsHeat t (expLift (-b)))⟫_ℝ := by
  letI := neutral_ground_kernel_markov ht
  rw [neutralGroundPairLaw,Measure.integral_compProd (exp_integrable ht b)]
  change (∫ r,∫ s,exp (b*(r-s)) ∂neutralGroundKernel t r ∂quarticRadiusLaw neutralChargeDensity)=_
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,
    L2.inner_def,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [open_interval,heat_row ht (-b),tilt_ae b neutralRegularMode,
    regularRadial_coe groundU (continuous_neutral_eigenfunction _)] with r hr h h₁ h₂
  simp_rw [show ∀ s,exp (b*(r-s))=exp (b*r)*exp (-b*s) by intro s; rw [←exp_add]; congr 1; ring]
  rw [integral_const_mul,row_exp ht hr,UV.OpticalPairVolume.prepared_density hr,smul_eq_mul,
    RCLike.inner_apply,conj_trivial,h,h₁,show neutralRegularMode r=_ from h₂]
  have ur := (neutral_first_regular_mode.2.2.2.1 r hr).ne'
  dsimp [groundU,groundE,normSq]
  field_simp [ur]

theorem exponential_moment {t : ℝ} (ht : 0<t) (b : ℝ) :
    (∫ x,exp (b*(x.1-x.2)) ∂neutralGroundPairLaw t) ≤
      exp (t*groundE)/normSq * (‖neutralRegularMode‖*(exp (2*b^2*t)*‖neutralRegularMode‖)) := by
  rw [ground_pair_read ht]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (exp_nonneg _) normSq_nonneg)
  let f := expLift (-b)
  let g := radialRealPart (neutralFriedrichsHeat t f)
  have e : ⟪tilt b neutralRegularMode,g⟫_ℝ=⟪neutralRegularMode,tilt b g⟫_ℝ := by
    simpa only [zero_add,tilt_zero] using (tilt_pair 0 b neutralRegularMode g).symm
  rw [e]
  apply (real_inner_le_norm ..).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have a := davies_heat ht b f
  unfold f expLift at a
  rw [(UV.OpticalPairVolume.lift_coordinates _).1,tilt_inverse] at a
  exact a

end UV.BandExchange

end

/-! Every even power of a neutral radial increment has the short-time Brownian scaling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.pair_interior from UV.NeutralTipHeatIncrement

theorem moment_integrable {t : ℝ} (ht : 0<t) (p : ℕ) :
    Integrable (fun x : ℝ×ℝ => |x.1-x.2|^p) (neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  apply Integrable.of_bound (C:=1) (by fun_prop)
  filter_upwards [UV.OpticalPairVolume.pair_interior t] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by constructor <;>
    linarith only [hx.1.1,hx.1.2,hx.2.1,hx.2.2]))

theorem power_estimate (z : ℝ) {t : ℝ} (ht : 0<t) (m : ℕ) :
    |z|^(2*m) ≤ (↑(2*m).factorial:ℝ)*t^m*(exp ((√t)⁻¹*z)+exp (-((√t)⁻¹)*z)) := by
  have hs := Real.sqrt_pos.mpr ht
  let a := (√t)⁻¹
  have ha : 0<a := by unfold a; positivity
  have h := Real.pow_div_factorial_le_exp (abs_nonneg (a*z)) (2*m)
  have h₁ : exp |a*z| ≤ exp (a*z)+exp (-a*z) := by
    rw [neg_mul]
    rcases le_total 0 (a*z) with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_nonneg _)
    · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (exp_nonneg _)
  replace h := (div_le_iff₀ (by positivity : (0:ℝ)<(↑(2*m).factorial:ℝ))).mp (h.trans h₁)
  rw [abs_mul,abs_of_pos ha,mul_pow,show a^(2*m)=(t^m)⁻¹ by
    rw [pow_mul]; unfold a; rw [inv_pow,Real.sq_sqrt ht.le,inv_pow],inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by dsimp [a]; ring)

def expBudget (T : ℝ) :=
  exp (T*groundE)/normSq * (‖neutralRegularMode‖*(exp 2*‖neutralRegularMode‖))

theorem expBudget_nonnegative (T : ℝ) : 0≤expBudget T :=
  mul_nonneg (div_nonneg (exp_nonneg _) normSq_nonneg) (by positivity)

theorem moment_bound (T : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ, 0<t → t≤T →
      (∫ x,|x.1-x.2|^(2*m) ∂neutralGroundPairLaw t) ≤ C*t^m := by
  have hC := expBudget_nonnegative T
  refine ⟨(↑(2*m).factorial:ℝ)*(expBudget T+expBudget T),by positivity,?_⟩
  intro t ht hT
  let a := (√t)⁻¹
  have aux (b : ℝ) (hb : b^2=t⁻¹) :
      (∫ x,exp (b*(x.1-x.2)) ∂neutralGroundPairLaw t) ≤ expBudget T := by
    apply (exponential_moment ht b).trans
    rw [hb,mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]
    have g : 0≤groundE := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hT g)) normSq_nonneg) (by positivity)
  have e : a^2=t⁻¹ := by dsimp [a]; rw [inv_pow,Real.sq_sqrt ht.le]
  have bd := integral_mono (moment_integrable ht (2*m))
    (((exp_integrable ht a).add (exp_integrable ht (-a))).const_mul ((↑(2*m).factorial:ℝ)*t^m))
    (fun x => power_estimate (x.1-x.2) ht m)
  simp only [Pi.add_apply] at bd
  rw [integral_const_mul,integral_add (exp_integrable ht a) (exp_integrable ht (-a))] at bd
  exact bd.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (aux a e) (aux (-a) ((neg_sq a).trans e))) (by positivity)).trans_eq (by ring))

end UV.BandExchange

end

/-! Dyadic observations have the same adjacent law at every scale on the actual continuous history space. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
private local instance : MeasurableSpace C(ℝ,ℝ) := borel _
private local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def gridTime (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

def edgeRead {T : ℝ} (n i : ℕ) (r : RadialHistory T) :=
  (r.val (gridTime T n (i+1)),r.val (gridTime T n i))

theorem meas_read {T : ℝ} (s : ℝ) : Measurable (fun r : RadialHistory T => r.val s) :=
  ((continuous_eval_const s).comp continuous_subtype_val).measurable

theorem meas_edge {T : ℝ} (n i : ℕ) : Measurable (edgeRead (T:=T) n i) :=
  (meas_read _).prodMk (meas_read _)

theorem edge_law {T : ℝ} (hT : 0<T) (n i : ℕ) (hi : i<2^n) :
    (neutralContinuousRadialLaw hT).map (edgeRead n i)=neutralGroundPairLaw (T/2^n) := by
  let read := fun r : RadialHistory T => fun j : Fin (2^n+1) => r.val (gridTime T n j.val)
  let read2 := fun p : NeutralGrid => fun j : Fin (2^n+1) => p j
  let pull := fun p : Fin (2^n+1) → ℝ => (p ⟨i+1,by omega⟩, p ⟨i,by omega⟩)
  have m : Measurable read := measurable_pi_lambda _ fun j => meas_read _
  have m2 : Measurable read2 := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have mp : Measurable pull := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have e : (neutralContinuousRadialLaw hT).map read=(neutralDyadicGrid T n).map read2 :=
    neutral_continuous_radial_grid hT n
  change (neutralContinuousRadialLaw hT).map (pull ∘ read)=_
  rw [←Measure.map_map mp m,e,Measure.map_map mp m2]
  exact neutral_grid_edge (div_pos hT (by positivity)) hi

def mesh : ℝ := 3/4
theorem mesh_pos : 0<mesh := by norm_num [mesh]

def scaled {T : ℝ} (n i : ℕ) (r : RadialHistory T) :=
  |(edgeRead n i r).1-(edgeRead n i r).2| / mesh^n

theorem meas_scaled {T : ℝ} (n i : ℕ) : Measurable (scaled (T:=T) n i) :=
  (((meas_edge n i).fst.sub (meas_edge n i).snd).abs).div_const _

theorem scaled_nonneg {T : ℝ} (n i : ℕ) (r : RadialHistory T) : 0≤scaled n i r :=
  div_nonneg (abs_nonneg _) (pow_nonneg mesh_pos.le _)

theorem edge_moment {T : ℝ} (hT : 0<T) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n i : ℕ, i<2^n →
      Integrable (fun r => scaled n i r^(2*m)) (neutralContinuousRadialLaw hT) ∧
      (∫ r,scaled n i r^(2*m) ∂neutralContinuousRadialLaw hT) ≤ C*((8/9:ℝ)^m)^n := by
  obtain ⟨C,hC,bound⟩ := moment_bound T m
  refine ⟨C*T^m,by positivity,?_⟩
  intro n i hi
  let t := T/2^n
  have ht : 0<t := div_pos hT (by positivity)
  have h := moment_integrable ht (2*m)
  have mm := (meas_edge (T:=T) n i).aemeasurable (μ:=neutralContinuousRadialLaw hT)
  let f := fun z : ℝ×ℝ => |z.1-z.2|^(2*m)
  have mf : Measurable f := by unfold f; fun_prop
  change Integrable f (neutralGroundPairLaw (T/2^n)) at h
  rw [←edge_law hT n i hi] at h
  have j := (integrable_map_measure mf.aestronglyMeasurable mm).mp h
  have e : (fun r : RadialHistory T => scaled n i r^(2*m))=
      fun r => f (edgeRead n i r)/(mesh^n)^(2*m) := by
    ext r
    rw [scaled,div_pow]
    rfl
  rw [e]
  refine ⟨j.div_const _,?_⟩
  rw [integral_div,integral_map mm mf.aestronglyMeasurable |>.symm,edge_law hT n i hi]
  apply (div_le_div_of_nonneg_right (bound t ht (div_le_self hT.le (one_le_pow₀ (by norm_num))))
    (pow_nonneg (pow_nonneg mesh_pos.le n) (2*m))).trans
  dsimp [t,mesh]
  have eq : ((8/9:ℝ)^m)^n = (((2*(3/4:ℝ)^2)^n)^m)⁻¹ := by
    rw [←inv_pow,←inv_pow,←pow_mul,Nat.mul_comm n m,pow_mul]
    norm_num
  rw [eq,←div_eq_mul_inv,div_pow,←mul_div_assoc,div_div,mul_pow, mul_pow]
  rw [←pow_mul,←pow_mul,←pow_mul]
  ring_nf

end UV.BandExchange

end

/-! Geometric summability over the entire dyadic tree yields a common moment majorant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
open scoped ENNReal

def scaleSum {T : ℝ} (m n : ℕ) (r : RadialHistory T) :=
  ∑ i ∈ Finset.range (2^n),scaled n i r^(2*m)

theorem scaleSum_nonneg {T : ℝ} (m n : ℕ) (r : RadialHistory T) : 0≤scaleSum m n r :=
  Finset.sum_nonneg fun i _ => pow_nonneg (scaled_nonneg ..) _

theorem scaleSum_bound {T : ℝ} (hT : 0<T) {m : ℕ} (hm : 10≤m) :
    (∀ n, Integrable (scaleSum m n) (neutralContinuousRadialLaw hT)) ∧
      Summable (fun n => ∫ r,scaleSum m n r ∂neutralContinuousRadialLaw hT) := by
  obtain ⟨C,hC,h⟩ := edge_moment hT m
  have cap : 2*(8/9:ℝ)^m<1 := by
    have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 8/9) (by norm_num) hm
    norm_num at e
    linarith
  have j n i (hi : i ∈ Finset.range (2^n)) := (h n i (Finset.mem_range.mp hi)).1
  refine ⟨fun n => integrable_finset_sum _ (j n),?_⟩
  apply ((summable_geometric_of_lt_one (by positivity) cap).mul_left C).of_nonneg_of_le
    (fun n => integral_nonneg (scaleSum_nonneg m n))
  intro n
  unfold scaleSum
  rw [integral_finset_sum _ (j n)]
  apply (Finset.sum_le_sum (fun i hi => (h n i (Finset.mem_range.mp hi)).2)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_pow]
  push_cast
  exact le_of_eq (by ring)

theorem integrable_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℕ → Ω → ℝ) (nn : ∀ n x, 0≤F n x) (hi : ∀ n, Integrable (F n) μ)
    (hs : Summable fun n => ∫ x,F n x ∂μ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ᵐ x ∂μ, ∀ n,F n x ≤ G x := by
  let g (n : ℕ) (x : Ω) := ENNReal.ofReal (F n x)
  have mg (n : ℕ) : AEMeasurable (g n) μ := (hi n).aemeasurable.ennreal_ofReal
  have h : (∫⁻ x,∑' n,g n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum mg]
    have e (n : ℕ) : (∫⁻ x,g n x ∂μ) = ENNReal.ofReal (∫ x,F n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (nn n))).symm
    simp_rw [e]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (nn n)) hs]
    exact ENNReal.ofReal_ne_top
  have meas := AEMeasurable.ennreal_tsum mg
  refine ⟨_,integrable_toReal_of_lintegral_ne_top meas h,?_⟩
  filter_upwards [ae_lt_top' meas h] with x hx
  intro n
  have e := ENNReal.toReal_mono hx.ne (ENNReal.le_tsum (fun i => g i x) n)
  simpa only [g,ENNReal.toReal_ofReal (nn n x)] using e

theorem power_majorant {T : ℝ} (hT : 0<T) {m : ℕ} (hm : 10≤m) :
    ∃ G : RadialHistory T → ℝ, Integrable G (neutralContinuousRadialLaw hT) ∧
      ∀ᵐ r ∂neutralContinuousRadialLaw hT, ∀ n i, i<2^n → scaled n i r^(2*m) ≤ G r := by
  obtain ⟨h₁,h₂⟩ := scaleSum_bound hT hm
  obtain ⟨G,iG,hG⟩ := integrable_majorant (scaleSum m) (scaleSum_nonneg m) h₁ h₂
  refine ⟨G,iG,?_⟩
  filter_upwards [hG] with r hr
  intro n i hi
  exact (Finset.single_le_sum (f:=fun i => scaled n i r^(2*m))
    (fun j _ => pow_nonneg (scaled_nonneg ..) _) (Finset.mem_range.mpr hi)).trans (hr n)

end UV.BandExchange

end

/-! One measurable edge modulus has all finite polynomial moments simultaneously. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge

abbrev EdgeKey := Σ n : ℕ, Fin (2^n)
def anchorKey : EdgeKey := ⟨0,⟨0,by decide⟩⟩

def score {T : ℝ} (i : EdgeKey) (r : RadialHistory T) : ℝ :=
  max 1 (scaled i.1 i.2.val r)

def modulus {T : ℝ} (r : RadialHistory T) : ℝ := ⨆ i,score i r

theorem meas_modulus {T : ℝ} : Measurable (modulus (T:=T)) :=
  Measurable.iSup fun i => measurable_const.max (meas_scaled i.1 i.2.val)

theorem cap_root {T : ℝ} {m : ℕ} (hm : 10≤m) (r : RadialHistory T) (G : ℝ)
    (h : ∀ n i,i<2^n → scaled n i r^(2*m) ≤ G) :
    1≤modulus r ∧ (∀ n i,i<2^n → scaled n i r ≤ modulus r) ∧ modulus r^(2*m) ≤ 1+G := by
  let k := 2*m
  have hk : 0<k := by dsimp [k]; omega
  have kg : 0≤G := (pow_nonneg (scaled_nonneg 0 0 r) _).trans (h 0 0 (by decide))
  let M := (1+G)^((k:ℝ)⁻¹)
  have e : M^k=1+G := by
    unfold M
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have le (i : EdgeKey) : score i r ≤ M := by
    apply le_of_pow_le_pow_left₀ hk.ne' (by unfold M; positivity)
    rw [e]
    unfold score
    rcases le_total 1 (scaled i.1 i.2.val r) with h₁|h₁
    · rw [max_eq_right h₁]
      exact (h i.1 i.2.val i.2.isLt).trans (le_add_of_nonneg_left zero_le_one)
    · rw [max_eq_left h₁,one_pow]; exact le_add_of_nonneg_right kg
  have bd : BddAbove (range fun i => score i r) := ⟨M,forall_mem_range.mpr le⟩
  have one : 1≤modulus r := (le_max_left _ _).trans
    (le_ciSup (f:=fun i => score i r) bd anchorKey)
  haveI : Nonempty EdgeKey := ⟨anchorKey⟩
  refine ⟨one,fun n i hi => (le_max_right _ _).trans (le_ciSup (f:=fun j => score j r) bd ⟨n,i,hi⟩),?_⟩
  exact (pow_le_pow_left₀ (zero_le_one.trans one) (ciSup_le le) k).trans_eq e

theorem modulus_edges {T : ℝ} (hT : 0<T) :
    ∀ᵐ r ∂neutralContinuousRadialLaw hT, 1≤modulus r ∧ ∀ n i, i<2^n →
      |r.val (gridTime T n (i+1))-r.val (gridTime T n i)| ≤ modulus r * mesh^n := by
  obtain ⟨G,_,h⟩ := power_majorant hT (m:=10) le_rfl
  filter_upwards [h] with r hr
  have c := cap_root le_rfl r (G r) hr
  exact ⟨c.1,fun n i hi => (div_le_iff₀ (pow_pos mesh_pos n)).mp (c.2.1 n i hi)⟩

theorem modulus_moment {T : ℝ} (hT : 0<T) (p : ℕ) :
    Integrable (fun r => modulus r^p) (neutralContinuousRadialLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  obtain ⟨G,iG,h⟩ := power_majorant hT (m:=10+p) (by omega)
  apply ((integrable_const (1:ℝ)).add iG).mono' (meas_modulus.pow_const _).aestronglyMeasurable
  filter_upwards [h] with r hr
  have c := cap_root (m:=10+p) (by omega) r (G r) hr
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans c.1) _)]
  exact (pow_le_pow_right₀ c.1 (show p ≤ 2*(10+p) by omega)).trans c.2.2

end UV.BandExchange

end

/-! From the same dyadic grid to all pairs of times on one continuous trajectory. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
open private UV.OpticalPairVolume.nearbyIndex UV.OpticalPairVolume.nearNode
  UV.OpticalPairVolume.near_le UV.OpticalPairVolume.near_tendsto from UV.NeutralTipContinuousPath

def idx (s : unitInterval) (n : ℕ) := UV.OpticalPairVolume.nearbyIndex s n

theorem floor_window (s : unitInterval) (n : ℕ) :
    (idx s n:ℝ) ≤ (2:ℝ)^n*(s:ℝ) ∧ (2:ℝ)^n*(s:ℝ)< (idx s n:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) s.property.1),Nat.lt_floor_add_one _⟩

theorem child (s : unitInterval) (n : ℕ) :
    idx s (n+1)=2*idx s n ∨ idx s (n+1)=2*idx s n+1 := by
  have h := floor_window s n
  have k := floor_window s (n+1)
  rw [pow_succ] at k
  have u : idx s (n+1)<2*idx s n+2 := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [h.2,k.1]
  have v : 2*idx s n < idx s (n+1)+1 := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [h.1,k.2]
  omega

theorem index_gap (s t : unitInterval) (n : ℕ) (h : (s:ℝ)-(t:ℝ)≤(1/2:ℝ)^n) :
    idx s n ≤ idx t n+1 := by
  have b : idx s n < idx t n+2 := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    rw [div_pow,one_pow,le_div_iff₀ (by positivity)] at h
    linarith only [(floor_window s n).1,(floor_window t n).2,h]
  omega

def edgeControl {T : ℝ} (r : RadialHistory T) : Prop :=
  1≤modulus r ∧ ∀ n i, i<2^n →
    |r.val (gridTime T n (i+1))-r.val (gridTime T n i)| ≤ modulus r * mesh^n

def sample {T : ℝ} (r : RadialHistory T) (s : unitInterval) (n : ℕ) :=
  r.val (gridTime T n (idx s n))

theorem sample_step {T : ℝ} {r : RadialHistory T} (hr : edgeControl r)
    (s : unitInterval) (n : ℕ) :
    dist (sample r s n) (sample r s (n+1)) ≤ modulus r * mesh^(n+1) := by
  have eqn : gridTime T (n+1) (2*idx s n)=gridTime T n (idx s n) := by
    unfold gridTime
    push_cast
    rw [pow_succ]
    ring
  rw [dist_comm,Real.dist_eq]
  unfold sample
  rw [←eqn]
  rcases child s n with e|e
  · rw [e,sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans hr.1) (pow_nonneg mesh_pos.le _)
  · have h : idx s (n+1) ≤ 2^(n+1) := UV.OpticalPairVolume.near_le s _
    rw [e]
    exact hr.2 _ _ (by omega)

theorem sample_limit {T : ℝ} (r : RadialHistory T) (s : unitInterval) :
    Tendsto (sample r s) atTop (𝓝 (r.val (T-T*(s:ℝ)))) := by
  have a : Tendsto (fun n => (UV.OpticalPairVolume.nearNode s n:ℝ)) atTop (𝓝 (s:ℝ)) :=
    tendsto_subtype_rng.mp (UV.OpticalPairVolume.near_tendsto s)
  apply (r.val.continuous.tendsto _ |>.comp (tendsto_const_nhds.sub (a.const_mul T))).congr
  intro n
  change r.val (T-T*((idx s n:ℝ)/(2:ℝ)^n))=r.val (gridTime T n (idx s n))
  rw [←mul_div_assoc]
  rfl

theorem sample_error {T : ℝ} {r : RadialHistory T} (hr : edgeControl r)
    (s : unitInterval) (n : ℕ) :
    |sample r s n - r.val (T-T*(s:ℝ))| ≤ 3 * (modulus r * mesh^n) := by
  let f := fun j => sample r s (j+n)
  have lim : Tendsto f atTop (𝓝 (r.val (T-T*(s:ℝ)))) := (tendsto_add_atTop_iff_nat n).mpr (sample_limit r s)
  have step (j : ℕ) : dist (f j) (f (j+1)) ≤ (modulus r * mesh^(n+1))*mesh^j := by
    dsimp [f]
    rw [show j+1+n=j+n+1 by omega,mul_assoc,←pow_add,show n+1+j=j+n+1 by omega]
    exact sample_step hr s _
  have h := dist_le_of_le_geometric_of_tendsto₀ mesh (modulus r * mesh^(n+1)) (by norm_num [mesh]) step lim
  dsimp [f] at h
  rw [zero_add,Real.dist_eq,pow_succ] at h
  exact h.trans_eq (by unfold mesh; ring)

theorem dyadic_close {T : ℝ} {r : RadialHistory T} (hr : edgeControl r)
    (s t : unitInterval) (n : ℕ) (h : |(s:ℝ)-(t:ℝ)| ≤ (1/2:ℝ)^n) :
    |r.val (T-T*(s:ℝ)) - r.val (T-T*(t:ℝ))| ≤ 7 * (modulus r * mesh^n) := by
  have a := index_gap s t n ((abs_le.mp h).2)
  have b := index_gap t s n (by linarith only [(abs_le.mp h).1])
  have step : |sample r s n - sample r t n| ≤ modulus r * mesh^n := by
    unfold sample
    rcases lt_trichotomy (idx s n) (idx t n) with z|z|z
    · have e : idx t n ≤ 2^n := UV.OpticalPairVolume.near_le t n
      rw [abs_sub_comm,show idx t n=idx s n+1 by omega]
      exact hr.2 _ _ (by omega)
    · rw [z,sub_self,abs_zero]
      exact mul_nonneg (zero_le_one.trans hr.1) (pow_nonneg mesh_pos.le _)
    · have e : idx s n ≤ 2^n := UV.OpticalPairVolume.near_le s n
      rw [show idx s n=idx t n+1 by omega]
      exact hr.2 _ _ (by omega)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp step,abs_le.mp (sample_error hr s n),abs_le.mp (sample_error hr t n)]

end UV.BandExchange

end

