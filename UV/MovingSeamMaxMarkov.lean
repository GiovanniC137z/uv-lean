import UV.MovingSeamMaxLeft
import UV.MovingSeamMaxRight

/-! Induction over dyadic subdivisions for the charged transition in either orientation, with no independent resampling of the middle endpoint. -/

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

def tick (T : ℝ) (m : ℕ) := T/2^m

theorem tick_pos (ht : 0 < T) (m : ℕ) : 0 < tick T m := by unfold tick; positivity

theorem tick_count (m : ℕ) : ((2^m:ℕ):ℝ) * tick T m = T := by
  unfold tick
  push_cast
  field_simp

theorem tick_half (m : ℕ) : tick M.T (m+1) = tick M.half.T m := by
  change M.T/2^(m+1) = M.T / 2 / 2^m
  rw [pow_succ]
  field_simp

theorem transition_eq {u : ℝ} (ht : 0 < T) (hu : 0 < u) (eq : T = u) :
    transition f ht = transition f hu := by subst u; rfl

theorem markov (m : ℕ) (b : Bool) {i : ℕ} (hi : i < 2^m) :
    Predicts (observeGrid M m b) (f.charged M.ht) (transition f (tick_pos M.ht m)) i := by
  induction m generalizing M b i with
  | zero =>
    rw [pow_zero] at hi
    obtain rfl : i = 0 := by omega
    rw [transition_eq f _ M.ht (by simp [tick])]
    exact predicts_single f M b
  | succ m ih =>
    rw [transition_eq f _ (tick_pos M.half.ht m) (tick_half M m)]
    by_cases he : i < 2^m
    · exact predicts_left f M m b he (ih _ _ he)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    rw [pow_succ] at hi
    have hy : i < 2^m := by omega
    exact predicts_right f M m b hy (ih _ _ hy)

end UV.MovingChargedDepth.Maximal
