import UV.MovingSeamMaxGenerator

/-! For each endpoint test, expand the exact heat pairing into its diagonal value, spatial generator and an L² remainder. -/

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
namespace Probe
variable (P : Probe)

def sourceTerm (H : Test) := (⟪vec H,P.source⟫).re

def errorTerm (H : Test) (t : ℝ) := (⟪vec H,P.defect t⟫).re

theorem pair_expansion (H : Test) (ht : 0 < t) :
    (∫ q, H.f q.1 * P.H.f q.2 ∂neutralGroundPairLaw t) =
      exp (t*energy) * ((∫ r, H.f r * P.H.f r ∂law) -
        t * (P.sourceTerm H + P.errorTerm H t)) := by
  rw [prepared_heat ht,←prepared_product,errorTerm,defect,
    RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_sub_right,inner_smul_right,inner_sub_right,
    Complex.sub_re,Complex.mul_re,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re,Complex.sub_re,sourceTerm]
  field_simp
  ring

theorem error_le (H : Test) (C : ℝ) (hC : ∀ r, H.f r ≤ C) (t : ℝ) :
    |P.errorTerm H t| ≤ C * ‖P.defect t‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  exact mul_le_mul_of_nonneg_right (vec_bound H C hC) (norm_nonneg _)

open private UV.OpticalPairVolume.real_pair_read UV.OpticalPairVolume.real_pair_integrable
  from UV.NeutralTipHeatIncrement

theorem spatial_source (H : Test) :
    P.sourceTerm H = ∫ r, unitWave r * H.f r * P.generator r ∂radialMeasure :=
  UV.OpticalPairVolume.real_pair_read (vec_read H) P.source_coe

theorem spatial_source_int (H : Test) :
    Integrable (fun r => unitWave r * H.f r * P.generator r) radialMeasure :=
  UV.OpticalPairVolume.real_pair_integrable (vec_read H) P.source_coe

end Probe

end UV.MovingChargedDepth.Maximal
