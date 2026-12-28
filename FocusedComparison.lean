import UV.NeutralTipPositiveHeat
import UV.NeutralTipHeatIncrement

/-! Exponential tilts act on the closed neutral form, including the singular endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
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
open scoped Topology ContDiff RealInnerProductSpace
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
open scoped Topology ContDiff RealInnerProductSpace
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

