import UV.MovingSeamMaxRule
import UV.MovingSeamMaxMarkov

/-! The maximal estimate and the endpoint drift estimate for each charged dyadic grid. Their inputs are now only two ordinary two-radius integrals. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping UV.OpticalMoment.Model UV.OpticalMoment.Product
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}

def kernel (ht : 0 < T) (m : ℕ) := transition f (tick_pos ht m)

instance kernel_prob (ht : 0 < T) (m : ℕ) : IsMarkovKernel (kernel f ht m) :=
  transition_prob f _

theorem kernel_law (m : ℕ) :
    f.marginalLaw ⊗ₘ kernel f M.ht m = edgeLaw f (tick_pos M.ht m) :=
  edge_eq f { M with T:=tick M.T m,ht:=tick_pos M.ht m }

def chargeError (hφ : Small φ) (R s ε η F : ℝ) :=
  let B := R+(size hφ + size hφ)
  quadratic s * (largest s ε B * η) + errorPrice s B ε * (16*F)

theorem dyadic (m : ℕ) (b : Bool) (w : Weights) (hs : 2 ≤ s) (he : 0 < ε) (hR : 0 ≤ R)
    (hφ : Small φ) (hσ : Small σ)
    (hv : Variation f.marginalLaw (edgeLaw f (tick_pos M.ht m)) φ σ (tick M.T m) η)
    (hd : Fourth (edgeLaw f (tick_pos M.ht m)) φ F) :
    (observeGrid M m b).endPrice (rule hφ (kernel f M.ht m) w) R (f.charged M.ht) s ≤
    ε^s + Grid.principal s * (√M.T)^s * moment f.marginalLaw σ s +
      8 * (2:ℝ)^m * chargeError hφ R s ε η F := by
  rw [←kernel_law f M m] at hv hd
  have h := costs (G:=observeGrid M m b) (μ:=f.charged M.ht) hφ hσ w hs
    (fun i hi => markov f M m b hi) (fun i hi => sample_marginal f M m b hi.le) hv hd
  refine ((observeGrid M m b).discrete _ R hR hs he M.ht (tick_pos M.ht m)
    (tick_count m) h).trans_eq ?_
  rw [show (observeGrid M m b).N = 2^m from rfl,Nat.cast_pow,Nat.cast_ofNat]
  rfl

theorem drift (m : ℕ) (hφ : Small φ) (hd : Fourth (edgeLaw f (tick_pos M.ht m)) φ F)
    (b : Bool) {i : ℕ} (hi : i ≤ 2^m) :
    (∫ p, (offset (kernel f M.ht m) φ ((observeGrid M m b).atTime i p))^4
      ∂f.charged M.ht) ≤ F := by
  rw [←kernel_law f M m] at hd
  exact (((hφ.offset _).pow 4).map_value (sample_marginal f M m b hi)).trans_le (hd.drift hφ)

end UV.MovingChargedDepth.Maximal
