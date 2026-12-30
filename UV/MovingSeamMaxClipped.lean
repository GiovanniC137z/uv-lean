import UV.MovingSeamMaxOutlay
import UV.MovingSeamMaxLower

/-! A measurable liminf of stopped grid costs dominates the full clipped continuous prefix, and the time mesh error tends to zero. -/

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
variable (h : Weight M.T) (hφ : Small φ)

theorem dominated_prefix (hR : 0 ≤ R) (hs : 2 ≤ s) (hc : Continuous φ) (p : M.Path)
    (hd : Tendsto (fun m => driftSize f M φ m p) atTop (𝓝 0)) :
    ENNReal.ofReal ((min R (prefixMax M h φ p))^s) ≤
      liminf (fun m => ENNReal.ofReal (pairCost f M h hφ R s m p)) atTop := by
  obtain ⟨k,hk,ht⟩ := clip_limit f M h hR hc p hd
  have h0 : 0 ≤ s := by linarith
  refine (ENNReal.tendsto_ofReal (ht.rpow_const (Or.inr h0))).liminf_eq.symm.le.trans
    (liminf_le_liminf (Eventually.of_forall (fun m => ENNReal.ofReal_le_ofReal ?_)))
  have hh := both_nonneg f M h hφ m hR p
  exact (Real.rpow_le_rpow (le_max_right _ _) (observed f M h hφ m (hk m) hR p) h0).trans
    (two_peaks s hh.1 hh.2)

def baseline (σ : ℝ → ℝ) (s : ℝ) :=
  Grid.principal s * (√M.T)^s * moment f.marginalLaw σ s

theorem baseline_nn (σ : ℝ → ℝ) (hs : 2 ≤ s) : 0 ≤ baseline f M σ s :=
  mul_nonneg (mul_nonneg (Grid.principal_pos hs).le (Real.rpow_nonneg (sqrt_nonneg _) _))
    (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))

theorem outlay_estimate (m : ℕ) (hs : 2 ≤ s) (he : 0 < ε) (hR : 0 ≤ R) (hσ : Small σ)
    {δ : ℕ → ℝ} {C : ℝ}
    (hv : Variation f.marginalLaw (edgeLaw f (tick_pos M.ht m)) φ σ (tick M.T m) (tick M.T m * δ m))
    (hd : Fourth (edgeLaw f (tick_pos M.ht m)) φ (C * (tick M.T m)^2)) :
    (∫ p, pairCost f M h hφ R s m p ∂f.charged M.ht) ≤
      (2:ℝ)^s * (2 * (ε^s + baseline f M σ s + outlay M.T hφ R s ε C δ m)) := by
  have h1 : Integrable (fun p => (crest f M h hφ m R p)^s) (f.charged M.ht) :=
    ((observeGrid M m false).moment_small (forwardRule f M h hφ m) R hR hs).integrable _
  have h2 : Integrable (fun p => (tailCrest f M h hφ m R p)^s) (f.charged M.ht) :=
    ((observeGrid M m true).moment_small (backwardRule f M h hφ m) R hR hs).integrable _
  unfold pairCost
  rw [integral_const_mul,integral_add h1 h2,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (dyadic f M m false (h.forward M.ht m) hs he hR hφ hσ hv hd)
    (dyadic f M m true (h.backward M.ht m) hs he hR hφ hσ hv hd)) (by positivity)

end UV.MovingChargedDepth.Maximal
