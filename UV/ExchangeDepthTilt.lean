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
