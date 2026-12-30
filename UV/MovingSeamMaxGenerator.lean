import UV.MovingSeamMaxProbe

/-! Identify the actual Friedrichs generator on the ground half-density and take its strong derivative along the charged grid. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

theorem tick_zero (T : ℝ) : Tendsto (tick T) atTop (𝓝 0) :=
  UV.OpticalMoment.tick_zero T

namespace Probe
variable (P : Probe)

theorem green : complexNeutralGreen P.source = vec P.H := by
  obtain ⟨w,v,hg,hv,hw⟩ := neutral_green_ground_multiplier
    (fun r => (P.dp r).div_const baseScale) (fun r => (P.dq r).div_const baseScale)
    (P.cd.div_const baseScale)
  have e : P.source = w := Lp.ext (P.source_coe.trans hw.symm)
  rw [e,hg]
  apply Lp.ext
  filter_upwards [hv,vec_read P.H,radial_in] with r h k hr
  rw [h,k,P.read r hr,wave_read hr]
  congr 1
  change P.p r / baseScale * mode r = _
  ring

def defect (t : ℝ) : RadialL2 :=
  t⁻¹ • (vec P.H - neutralFriedrichsHeat t (vec P.H)) - P.source

theorem defect_zero (ht : 0 < T) :
    Tendsto (fun m => ‖P.defect (tick T m)‖) atTop (𝓝 0) := by
  have h := (selection_generator_limit _ (tick_pos ht) (tick_zero T)
    (regularRadial P.generator P.cg) 0).1
  change Tendsto (fun m => (tick T m)⁻¹ • (complexNeutralGreen P.source -
    neutralFriedrichsHeat (tick T m) (complexNeutralGreen P.source))) atTop (𝓝 P.source) at h
  rw [P.green] at h
  simpa only [defect,sub_self,norm_zero] using (h.sub_const P.source).norm

end Probe

end UV.MovingChargedDepth.Maximal
