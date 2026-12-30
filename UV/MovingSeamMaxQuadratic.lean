import UV.MovingSeamMaxCancellation

/-! Exact integrated square displacement under the stationary neutral transition, including the strong generator remainder. -/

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

theorem expansion (ht : 0 < t) (H : Test) :
    (∫ q, H.f q.1 * (move P.H.f q.1 q.2)^2 ∂neutralGroundPairLaw t) =
    (∫ q, H.f q.1 * P.squared.H.f q.2 ∂neutralGroundPairLaw t) -
    2*(∫ q, (times H P.H).f q.1 * P.H.f q.2 ∂neutralGroundPairLaw t) +
    (∫ q, (times H P.squared.H).f q.1 * identity.H.f q.2 ∂neutralGroundPairLaw t) := by
  letI := neutral_ground_pair_probability ht
  have hi (F G : Test) : Integrable (fun q => F.f q.1 * G.f q.2) (neutralGroundPairLaw t) :=
    (((test_small F).comp measurable_fst).mul ((test_small G).comp measurable_snd)).integrable _
  have hj := (hi (times H P.H) P.H).const_mul 2
  rw [←integral_const_mul,←integral_sub (hi H _) hj,
    ←integral_add ((hi H _).sub' hj) (hi _ _)]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by simp only [squared,identity,times,one,move]; ring

def remainder (t : ℝ) (H : Test) :=
  2 * P.errorTerm (times H P.H) t - P.squared.errorTerm H t -
    identity.errorTerm (times H P.squared.H) t

theorem bracket (ht : 0 < t) (H : Test) (he : P.agrees σ) :
    (∫ q, H.f q.1 * (move P.H.f q.1 q.2)^2 ∂neutralGroundPairLaw t) =
    t * exp (t*energy) * (2 * (∫ x, H.f x * (σ x)^2 ∂law) + P.remainder t H) := by
  rw [P.expansion ht, pair_expansion _ _ ht, pair_expansion _ _ ht, pair_expansion _ _ ht,
    ←P.source_cancellation H he,remainder]
  linear_combination -exp (t*energy) * P.diagonal_cancellation H

end Probe

end UV.MovingChargedDepth.Maximal
