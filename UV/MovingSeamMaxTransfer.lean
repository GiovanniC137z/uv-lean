import UV.MovingSeamMaxPhysical

/-! On the almost sure interior event replace the bounded representative by the literal exponential. Both the time maximum and the ordered-pair maximum are unchanged. -/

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

theorem space_transfer (b : ℝ) (p : M.Path)
    (hp : ∀ r ∈ Icc (0:ℝ) M.T, p.val r ∈ Ioo (0:ℝ) 1) :
    spaceMax M (physicalMark b) p = spaceMax M (mark b).H.f p := by
  unfold spaceMax height
  apply congrArg sSup
  apply Set.image_congr
  intro t ht
  dsimp only [pathValue]
  rw [mark_read b (hp t ht)]
  rfl

theorem transform_transfer (b ν : ℝ) (p : M.Path)
    (hp : ∀ r ∈ Icc (0:ℝ) M.T, p.val r ∈ Ioo (0:ℝ) 1) :
    intervalMax M b ν p = width M.T (transform ν (pathValue M (mark b).H.f p)) := by
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) M.T) :
      transform ν (pathValue M (physicalMark b) p) x = transform ν (pathValue M (mark b).H.f p) x := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [pathValue]
    rw [mark_read b (hp t (uIcc_subset_Icc (left_mem_Icc.mpr M.ht.le) hx ht))]
    rfl
  unfold intervalMax width
  apply congrArg sSup
  apply Set.image_congr
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp only
  rw [he x hx,he y hy]

theorem pathwise_mark (b ν : ℝ) :
    ∀ᵐ p ∂f.charged M.ht,
      intervalMax M b ν p ≤ freqDecay ν * ((M.T+2) * spaceMax M (mark b).H.f p +
        (phase M.T ν).oscillation M (mark b).H.f p) := by
  filter_upwards [inside f M] with p hp
  rw [transform_transfer M b ν p hp]
  exact combine M.ht (path_continuous M (mark_c _) p) ν

end UV.MovingChargedDepth.Maximal
