import UV.RelativisticFlightJump

/-! The original positive jump form on a plane wave has real spectral cost √(m²+|p|²)−m. All integrals of the squared difference are absolute, including at the singular origin. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

def deficiency (p z:S):=1-Real.cos ⟪z,p⟫
theorem deficiency_nn (p z:S):0≤deficiency p z:=sub_nonneg.mpr (Real.cos_le_one _)
theorem deficiency_m (p:S):Measurable (deficiency p):=
  measurable_const.sub (Real.continuous_cos.measurable.comp (dot_m measurable_id measurable_const))

theorem displacement_energy (p z:S):
    ‖(1:ℂ)-twoBandDisplacementWave p z‖^2/2=deficiency p z:=by
  rw [norm_sub_rev,twoBandDisplacementWave,←Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]
  simp [deficiency];ring

theorem loss_resolved (p:S) (v:ℝ):
    (∫⁻ z,ENNReal.ofReal (deficiency p (shift (v,z))) ∂heat)=ENNReal.ofReal (loss ‖p‖ v):=by
  let g:=fun z:S=>twoBandDisplacementWave p (shift (v,z))
  have j:Integrable g heat:=(integrable_const (1:ℝ)).mono'
    (by unfold g shift twoBandDisplacementWave;fun_prop)
    (.of_forall fun _=>(twoBand_displacement_wave_norm ..).le)
  have e (z:S):deficiency p (shift (v,z))= -((g z-1).re):=by
    simp [deficiency,g,twoBandDisplacementWave]
  have h:Integrable (fun z=>deficiency p (shift (v,z))) heat:=by
    simp_rw [e]
    exact (j.sub (integrable_const _)).re.neg
  rw [←ofReal_integral_eq_lintegral_ofReal h (.of_forall fun _=>deficiency_nn ..)]
  simp_rw [e]
  have z:(∫ a,(g a-1).re ∂heat)=(∫ a,g a-1 ∂heat).re:=
    integral_re (f:=fun a=>g a-1) (j.sub (integrable_const _))
  rw [integral_neg,z]
  unfold g
  rw [symbol];simp

theorem kinetic_energy {m:ℝ} (hm:0<m) (p:S):
    (∫⁻ z,ENNReal.ofReal (‖(1:ℂ)-twoBandDisplacementWave p z‖^2/2) ∂levy m)=
      ENNReal.ofReal (√(m^2+‖p‖^2)-m):=by
  simp_rw [displacement_energy]
  rw [jump_integral m (deficiency_m p).ennreal_ofReal]
  have a:Measurable (fun z=>ENNReal.ofReal (deficiency p (shift z))):=
    ((deficiency_m _).comp shift_m).ennreal_ofReal
  rw [leaps,lintegral_prod _ a.aemeasurable]
  simp_rw [loss_resolved]
  rw [←ofReal_integral_eq_lintegral_ofReal (loss_speed_int _ _)
    (.of_forall fun _=>loss_nn ..),loss_speed_mass hm];rfl


end UV.Flight
