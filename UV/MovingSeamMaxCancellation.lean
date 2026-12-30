import UV.MovingSeamMaxPairing

/-! Cancellation of both the potential and the linear derivative terms. The remaining local variance has coefficient two. -/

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

def agrees (σ : ℝ → ℝ) := ∀ r ∈ Ioo (0:ℝ) 1, σ r = P.q r

theorem spatial_identity (hr : r ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    2 * (unitWave r*(c * P.H.f r) * P.generator r)
      - unitWave r*c * P.squared.generator r
      - unitWave r*(c * (P.H.f r * P.H.f r)) * identity.generator r =
    2 * (unitWave r^2 * (c * (P.q r)^2)) := by
  simp only [generator,squared,identity,P.read r hr,wave_read hr]
  ring

theorem source_cancellation (H : Test) (he : P.agrees σ) :
    2 * P.sourceTerm (times H P.H) - P.squared.sourceTerm H -
      identity.sourceTerm (times H P.squared.H) =
        2 * ∫ x, H.f x * (σ x)^2 ∂law := by
  have h1 := (P.spatial_source_int (times H P.H)).const_mul 2
  have h2 := P.squared.spatial_source_int H
  have h3 := identity.spatial_source_int (times H P.squared.H)
  rw [spatial_source,spatial_source,spatial_source,wave_integral,
    ←integral_const_mul,←integral_sub h1 h2,←integral_sub (h1.sub' h2) h3,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [radial_in] with r hr
  rw [he r hr]
  exact P.spatial_identity hr (H.f r)

theorem diagonal_cancellation (H : Test) :
    2 * (∫ x, (times H P.H).f x * P.H.f x ∂law) -
        (∫ x, H.f x * P.squared.H.f x ∂law) -
        (∫ x, (times H P.squared.H).f x * identity.H.f x ∂law) = 0 := by
  simp only [squared,identity,times,one,mul_one,mul_assoc]
  ring

end Probe

end UV.MovingChargedDepth.Maximal
