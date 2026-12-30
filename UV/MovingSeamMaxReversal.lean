import UV.MovingSeamMaxOrientation

/-! Forward–reverse subtraction for every prefix at once. The mesh drift correction is the discrete integration by parts of the same one-step drift at the two endpoints. -/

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

theorem reversal (m : ℕ) {k : ℕ} (hk : k ≤ 2^m) (p : M.Path) :
    2*h.approx m (pathValue M φ p) k =
      front f M h hφ m k p - back f M h hφ m (2^m) p +
        back f M h hφ m (2^m-k) p -
          sumIncr (atNode M.T m h.h) (adjustments f M φ m p) k := by
  induction k with
  | zero => simp [Weight.approx,sumIncr,front,Grid.raw]
  | succ i ih =>
    have hi := Nat.le_of_succ_le hk
    specialize ih hi
    unfold Weight.approx sumIncr at ih ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linear_combination ih - front_step f M h hφ m hk p + back_step f M h hφ m hk p

def crest (m : ℕ) (R : ℝ) :=
  (observeGrid M m false).peak (forwardRule f M h hφ m) R (2^m)

def tailCrest (m : ℕ) (R : ℝ) :=
  (observeGrid M m true).peak (backwardRule f M h hφ m) R (2^m)

theorem both_nonneg (m : ℕ) (hR : 0 ≤ R) (p : M.Path) :
    0 ≤ crest f M h hφ m R p ∧ 0 ≤ tailCrest f M h hφ m R p :=
  ⟨(observeGrid M m false).peak_nonneg _ _ hR _ p,
    (observeGrid M m true).peak_nonneg _ _ hR _ p⟩

theorem under {x A : ℝ} (h : min R |x| ≤ A) (hu : A < R) : |x| ≤ A :=
  (min_le_iff.mp h).resolve_left (not_le.mpr hu)

end UV.MovingChargedDepth.Maximal
