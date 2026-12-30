import UV.MovingSeamMaxRule
import UV.MovingSeamMaxDeterministic

/-! A bound for weighted changes of drift. Only this vanishing term may depend on the derivative of the deterministic amplitude. -/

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
namespace Weight
variable (h : Weight T)

def forward (ht : 0 < T) (m : ℕ) : Weights where
  w i := atNode T m h.h (min i (2^m))
  unit _ := h.bound _ (stamp_mem ht m false (min_le_right _ _))

def backward (ht : 0 < T) (m : ℕ) : Weights where
  w i := atNode T m h.h (2^m-(i+1))
  unit _ := h.bound _ (stamp_mem ht m false (Nat.sub_le _ _))

def stability := 2+h.rate*T

theorem stability_nn (ht : 0 < T) : 0 ≤ h.stability :=
  add_nonneg (by norm_num) (mul_nonneg h.rate_nn ht.le)

theorem stable (ht : 0 < T) (m : ℕ) (u : ℕ → ℝ) {k : ℕ} (hk : k ≤ 2^m)
    {L : ℝ} (hb : ∀ i, i ≤ 2^m → |u i| ≤ L) :
    |sumIncr (atNode T m h.h) u k| ≤ h.stability*L := by
  have hn : 0 ≤ L := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have endpt (i : ℕ) (hi : i ≤ 2^m) : |atNode T m h.h i * u i| ≤ L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.bound _ (stamp_mem ht m false hi))).trans
      (hb i hi)
  rw [summation]
  refine (abs_sub _ _).trans (le_trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (endpt k hk) (endpt 0 (Nat.zero_le _))))
    (Finset.abs_sum_le_sum_abs _ _)) ?_)
  have hz : 0 ≤ h.rate * tick T m := mul_nonneg h.rate_nn (tick_pos ht m).le
  refine le_trans (add_le_add le_rfl (Finset.sum_le_sum (g:=fun _ => h.rate*tick T m * L) ?_)) ?_
  · intro i hi
    have hi' := (Finset.mem_range.mp hi).trans_le hk
    rw [abs_mul]
    exact mul_le_mul (h.step ht m hi') (hb _ hi') (abs_nonneg _) hz
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,stability]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (stamp_mem ht m false hk).2 h.rate_nn) hn
  rw [←stamp_count] at he
  linarith only [he]

end Weight

end UV.MovingChargedDepth.Maximal
