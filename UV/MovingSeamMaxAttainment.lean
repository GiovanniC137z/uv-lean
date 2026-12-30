import UV.MovingSeamMaxFullInterval

/-! For interior observables, the weighted integral has the claimed endpoint formula and its supremum on the time slab is attained by an ordered interval, almost surely. -/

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

theorem width_ge_on {E : Type} [NormedAddCommGroup E] {u : ℝ → E}
    (hc : ContinuousOn u (Icc (0:ℝ) T)) (hx : x ∈ Icc (0:ℝ) T) (hy : y ∈ Icc (0:ℝ) T) :
    ‖u y - u x‖ ≤ width T u := by
  have h : ContinuousOn (fun q : ℝ × ℝ => ‖u q.2-u q.1‖) (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) :=
    ((hc.comp continuous_snd.continuousOn (fun _ e => e.2)).sub
      (hc.comp continuous_fst.continuousOn (fun _ e => e.1))).norm
  exact le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image h) ⟨(x,y),⟨hx,hy⟩,rfl⟩

namespace CWeight
variable (w : CWeight M.T)

def integral (u : ℝ → ℝ) (x y : ℝ) :=
  w.h y * (u y:ℂ) - w.h x * (u x:ℂ) - ∫ r in x..y, w.d r * (u r:ℂ)

theorem attained (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x) :
    ∀ᵐ p ∂f.charged M.ht,
      (∀ x ∈ Icc (0:ℝ) M.T, ∀ y ∈ Icc (0:ℝ) M.T,
        ‖w.integral M (pathValue M φ p) x y‖ ≤ w.oscillation M φ p) ∧
      (∃ x ∈ Icc (0:ℝ) M.T, ∃ y ∈ Icc (0:ℝ) M.T, x ≤ y ∧
        w.oscillation M φ p = ‖w.integral M (pathValue M φ p) x y‖) := by
  filter_upwards [inside f M] with p hp
  obtain ⟨n,hn⟩ := (in_window M.ht p hp).exists
  have cu := Interior.path_c M d p hp
  have cv := path_continuous M (Interior.bounded_c n hc) p
  have he t ht := w.same_up_to_constant M cu cv.continuousOn
    (Interior.shift n hc - φ middle) (fun r hr => Interior.recover n hc d (hn r hr)) (x:=t) ht
  have ha : w.oscillation M (Interior.bounded n hc).H.f p = w.oscillation M φ p := by
    unfold oscillation width
    apply congrArg sSup
    apply Set.image_congr
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    dsimp only
    rw [he x hx,he y hy]
  have hi {x y : ℝ} (hx : x ∈ Icc (0:ℝ) M.T) (hy : y ∈ Icc (0:ℝ) M.T) :
      w.integral M (pathValue M φ p) x y =
      w.against (pathValue M (Interior.bounded n hc).H.f p) y -
      w.against (pathValue M (Interior.bounded n hc).H.f p) x := by
    rw [he y hy,he x hx,w.endpoints M cu _ _ hx hy]; rfl
  rw [←ha]
  constructor
  · intro x hx y hy
    rw [hi hx hy]
    exact width_ge (w.against_cont cv) hx hy
  obtain ⟨x,hx,y,hy,hxy,hw⟩ := width_at M.ht (w.against_cont cv)
  exact ⟨_,hx,_,hy,hxy,hw.trans (congrArg norm (hi hx hy).symm)⟩

end CWeight

end UV.MovingChargedDepth.Maximal
