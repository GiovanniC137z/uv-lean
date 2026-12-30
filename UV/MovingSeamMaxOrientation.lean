import UV.MovingSeamMaxDrift
import UV.MovingSeamMaxStability
import UV.MovingSeamMaxIntegral

/-! The two transforms use the same physical edge with opposite orientations and the same deterministic weight. Their difference contains the discrete gradient plus an endpoint drift difference. -/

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

def forwardRule (m : ℕ) := rule hφ (kernel f M.ht m) (h.forward M.ht m)

def backwardRule (m : ℕ) := rule hφ (kernel f M.ht m) (h.backward M.ht m)

def front (m : ℕ) := (observeGrid M m false).raw (forwardRule f M h hφ m)

def back (m : ℕ) := (observeGrid M m true).raw (backwardRule f M h hφ m)

def pathValue (φ : ℝ → ℝ) (p : M.Path) (t : ℝ) := φ (p.val t)

theorem reverse_node (m : ℕ) {i : ℕ} (hi : i ≤ 2^m) (p : M.Path) :
    (observeGrid M m true).atTime (2^m-i) p = (observeGrid M m false).atTime i p := by
  rw [sample,sample]
  congr 1
  simp only [stamp,if_true,Bool.false_eq_true,if_false,Nat.cast_sub hi,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem front_step (m : ℕ) {i : ℕ} (hi : i < 2^m) (p : M.Path) :
    front f M h hφ m (i+1) p = front f M h hφ m i p + atNode M.T m h.h i *
      (atNode M.T m (pathValue M φ p) (i+1) - atNode M.T m (pathValue M φ p) i -
        adjustments f M φ m p i) := by
  unfold front Grid.raw
  rw [Finset.sum_range_succ]
  simp only [Grid.jump,forwardRule,rule,Weight.forward,min_eq_left hi.le,innovation,move,
    adjustments,sample,pathValue,atNode]

theorem back_step (m : ℕ) {i : ℕ} (hi : i < 2^m) (p : M.Path) :
    back f M h hφ m (2^m-i) p = back f M h hφ m (2^m-(i+1)) p + atNode M.T m h.h i *
      (atNode M.T m (pathValue M φ p) i - atNode M.T m (pathValue M φ p) (i+1) -
        adjustments f M φ m p (i+1)) := by
  have he : 2^m-(i+1)+1 = 2^m-i := by omega
  unfold back Grid.raw
  rw [←he,Finset.sum_range_succ]
  congr 1
  simp only [Grid.jump,backwardRule,rule,Weight.backward,he,Nat.sub_sub_self hi.le,
    reverse_node M m hi.le,reverse_node M m (show i+1 ≤ 2^m from hi),innovation,move,
    adjustments,sample,pathValue,atNode]

end UV.MovingChargedDepth.Maximal
