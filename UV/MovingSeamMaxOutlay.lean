import UV.MovingSeamMaxMoment
import UV.MovingSeamMaxRates

/-! The accumulated fourth-order remainder is O(mesh), and the accumulated conditional variance error tends to zero independently of the weights. -/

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

def outlay (T : ℝ) (hφ : Small φ) (R s ε C : ℝ) (δ : ℕ → ℝ) (m : ℕ) :=
  8 * (2:ℝ)^m * chargeError hφ R s ε (tick T m * δ m) (C * (tick T m)^2)

theorem outlay_zero (T : ℝ) (hφ : Small φ) (R s ε C : ℝ) {δ : ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) : Tendsto (outlay T hφ R s ε C δ) atTop (𝓝 0) := by
  let B := R+(size hφ + size hφ)
  let a := 8*T*quadratic s*largest s ε B
  let b := 8*T*errorPrice s B ε*16*C
  have he (m : ℕ) : outlay T hφ R s ε C δ m = a*δ m + b*tick T m := by
    have hh := tick_count (T:=T) m
    push_cast at hh
    unfold a b B outlay chargeError
    linear_combination (8 * quadratic s * largest s ε (R+(size hφ + size hφ)) * δ m +
      8 * errorPrice s (R+(size hφ + size hφ)) ε * 16 * C * tick T m) * hh
  simp_rw [funext he]
  simpa only [mul_zero,add_zero] using (hd.const_mul a).add ((tick_zero T).const_mul b)

def pairCost (R s : ℝ) (m : ℕ) (p : M.Path) :=
  (2:ℝ)^s * ((crest f M h hφ m R p)^s + (tailCrest f M h hφ m R p)^s)

theorem pairCost_nn (hR : 0 ≤ R) (s : ℝ) (m : ℕ) (p : M.Path) :
    0 ≤ pairCost f M h hφ R s m p := by
  obtain ⟨hu,hv⟩ := both_nonneg f M h hφ m hR p
  unfold pairCost
  positivity

theorem cost_integrable (hR : 0 ≤ R) (hs : 2 ≤ s) (m : ℕ) :
    Integrable (pairCost f M h hφ R s m) (f.charged M.ht) := by
  have h1 := ((observeGrid M m false).moment_small (forwardRule f M h hφ m) R hR hs).integrable
    (f.charged M.ht)
  have h2 := ((observeGrid M m true).moment_small (backwardRule f M h hφ m) R hR hs).integrable
    (f.charged M.ht)
  exact (h1.add'' h2).const_mul _

end UV.MovingChargedDepth.Maximal
