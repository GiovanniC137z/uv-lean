import UV.MovingSeamMaxTransfer
import UV.MovingSeamMaxSpatialPrice

/-! Simultaneous frequency and spatial decay for every s ≥ 2. The same estimates control the separate supremum of the instantaneous exponential mark. -/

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
variable {b ν d : ℝ} {N : ℕ}

def combinedPrice (s : ℝ) (N : ℕ) :=
  (2:ℝ)^s * ((M.T+2)^s * spacePrice f M s N + variationPrice f M s N)

theorem combinedPrice_nn (hs : 2 ≤ s) (N : ℕ) : 0 ≤ combinedPrice f M s N := by
  have hT := M.ht
  have h1 := spacePrice_nn f M hs N
  have h2 := variationPrice_nn f M hs N
  unfold combinedPrice
  positivity

theorem physical_spatial (hs : 2 ≤ s) (N : ℕ) (hb : 0 ≤ b) :
    MomentLE (f.charged M.ht) s (spaceMax M (physicalMark b))
      ((spatialDecay b N)^s * spacePrice f M s N) := by
  refine (spatial_mark f M hs N hb).dom (by linarith) ?_
  filter_upwards [inside f M] with p hp
  exact ⟨spaceMax_nn M (physical_c b) p,(space_transfer M b p hp).le⟩

theorem joint (hs : 2 ≤ s) (N : ℕ) (hb : 0 ≤ b) (ν : ℝ) :
    MomentLE (f.charged M.ht) s (intervalMax M b ν)
      ((freqDecay ν * spatialDecay b N)^s * combinedPrice f M s N) := by
  have ht : 0 ≤ M.T + 2 := by linarith [M.ht]
  have hs' : 0 ≤ s := by linarith
  have hd := (spatialDecay_pos hb N).le
  have h1 := (spatial_mark f M hs N hb).scale (spaceMax_nn M (mark_c b)) ht
  have h2 := oscillating_mark f M (phase M.T ν) hs N hb
  have u : ∀ p, 0 ≤ (M.T+2) * spaceMax M (mark b).H.f p :=
    fun p => mul_nonneg ht (spaceMax_nn M (mark_c _) p)
  have v := (phase M.T ν).oscillation_nn M (mark_c b)
  have h3 := h1.add h2 hs'
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (spacePrice_nn f M hs N)))
    (mul_nonneg (by positivity) (variationPrice_nn f M hs N))
    (measurable_const.mul (spaceMax_m M (mark_c b))) u v
  have h4 := h3.scale (fun p => add_nonneg (u p) (v p)) (freqDecay_pos ν).le
  refine (h4.dom hs' ?_).weaken ?_
  · filter_upwards [pathwise_mark f M b ν] with p hp
    exact ⟨interval_nn M b ν p,hp⟩
  rw [Real.mul_rpow (freqDecay_pos _).le hd,combinedPrice]
  exact le_of_eq (by ring)

end UV.MovingChargedDepth.Maximal
