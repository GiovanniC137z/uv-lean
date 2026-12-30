import UV.MovingSeamMaxComplexWidth

/-! On a trajectory which stays in the core, adding the normalization constant to the spatial observable cancels exactly in the weighted increment. -/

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
namespace CWeight
variable (w : CWeight M.T)

theorem same_up_to_constant {u v : ℝ → ℝ} (cu : ContinuousOn u (Icc (0:ℝ) M.T))
    (cv : ContinuousOn v (Icc (0:ℝ) M.T)) (k : ℝ)
    (he : ∀ t ∈ Icc (0:ℝ) M.T, v t = u t + k)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) M.T) : w.against v x = w.against u x := by
  have hi {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0:ℝ) M.T)) :
      IntervalIntegrable (fun t => w.d t * (g t:ℂ)) volume 0 x :=
    ((w.smooth.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hg)).mono
      (uIcc_subset_Icc (left_mem_Icc.mpr M.ht.le) hx)).intervalIntegrable
  apply Complex.ext
  · rw [w.re_eq x (hi cv),w.re_eq x (hi cu)]
    exact Interior.constant_shift _ cu k he hx
  rw [w.im_eq x (hi cv),w.im_eq x (hi cu)]
  exact Interior.constant_shift _ cu k he hx

theorem local_limit (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x) :
    ∀ᵐ p ∂f.charged M.ht,
      Tendsto (fun n => w.oscillation M (Interior.bounded n hc).H.f p) atTop
        (𝓝 (w.oscillation M φ p)) := by
  filter_upwards [inside f M] with p hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [in_window M.ht p hp] with n hn
  have he t ht := w.same_up_to_constant M (Interior.path_c M d p hp)
    (path_continuous M (Interior.bounded_c n hc) p).continuousOn
    (Interior.shift n hc - φ middle) (fun r hr => Interior.recover n hc d (hn r hr)) (x:=t) ht
  unfold oscillation width
  apply congrArg sSup
  apply Set.image_congr
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  dsimp only
  rw [he x hx,he y hy]

theorem maximal_interior (hc : ContDiffOn ℝ 1 σ (Ioo (0:ℝ) 1))
    (d : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt φ (σ x) x)
    (hs : 2 ≤ s) (hi : Integrable (fun x => |σ x|^s) f.marginalLaw) :
    AEStronglyMeasurable (w.oscillation M φ) (f.charged M.ht) ∧
    MomentLE (f.charged M.ht) s (w.oscillation M φ)
      (coefficient s * (√M.T)^s * moment f.marginalLaw σ s) := by
  have h := w.local_limit f M hc d
  have m (n : ℕ) := w.oscillation_m M (Interior.bounded_c n hc)
  have h0 : 0 ≤ s := by linarith
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (m n).aestronglyMeasurable) h,
    MomentLE.pass m (fun n => ?_) h h0⟩
  have hv := w.maximal f M (Interior.bounded n hc) hs (Interior.bounded_c n hc)
    (restrict_small (Interior.regular n hc).continuous) (Interior.agrees n hc)
  exact hv.weaken (mul_le_mul_of_nonneg_left (Interior.budget f n h0 hi)
    (mul_nonneg (coefficient_pos hs).le (by positivity)))

end CWeight

end UV.MovingChargedDepth.Maximal
