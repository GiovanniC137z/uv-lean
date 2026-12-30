import UV.MovingSeamMaxReversal

/-! Bound a clipped prefix by the two stopped maxima. The only subtraction is the nonnegative vanishing drift cost. The clipping parameter is removed after passage to the limit. -/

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

def debit (m : ℕ) (φ : ℝ → ℝ) (p : M.Path) :=
  h.stability * driftSize f M φ m p

theorem debit_nn (m : ℕ) (φ : ℝ → ℝ) (p : M.Path) : 0 ≤ debit f M h m φ p :=
  mul_nonneg (h.stability_nn M.ht) (sqrt_nonneg _)

theorem observed (m : ℕ) {k : ℕ} (hk : k ≤ 2^m) (hR : 0 ≤ R) (p : M.Path) :
    max (min R |h.approx m (pathValue M φ p) k| - debit f M h m φ p) 0 ≤
      2 * max (crest f M h hφ m R p) (tailCrest f M h hφ m R p) := by
  let B := max (crest f M h hφ m R p) (tailCrest f M h hφ m R p)
  have hb : 0 ≤ B := (both_nonneg f M h hφ m hR p).1.trans (le_max_left _ _)
  have hd := debit_nn f M h m φ p
  refine max_le ?_ (mul_nonneg (by norm_num) hb)
  change _ ≤ 2 * B
  by_cases hr : B < R
  · have hf : |front f M h hφ m k p| ≤ B := under
      (((observeGrid M m false).clipped (forwardRule f M h hφ m) R hR hk p).trans
        (le_max_left _ _)) hr
    have hg (i : ℕ) (hi : i ≤ 2^m) : |back f M h hφ m i p| ≤ B := under
      (((observeGrid M m true).clipped (backwardRule f M h hφ m) R hR hi p).trans
        (le_max_right _ _)) hr
    have hs : |sumIncr (atNode M.T m h.h) (adjustments f M φ m p) k| ≤ debit f M h m φ p :=
      h.stable M.ht m _ hk (fun i hi => adjustment_bound f M φ m p hi)
    have he := reversal f M h hφ m hk p
    refine sub_le_iff_le_add.mpr ((min_le_right _ _).trans (abs_le.mpr ?_))
    have hg₁ := abs_le.mp (hg (2^m) le_rfl)
    have hg₂ := abs_le.mp (hg _ (Nat.sub_le (2^m) k))
    constructor <;> linarith only [hb,hd,he,abs_le.mp hf,hg₁,hg₂,abs_le.mp hs]
  refine sub_le_iff_le_add.mpr ((min_le_left _ _).trans ?_)
  linarith only [not_lt.mp hr,hb,hd]

theorem two_peaks (s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2*max x y)^s ≤ (2:ℝ)^s * (x^s+y^s) := by
  rw [Real.mul_rpow (by norm_num) (hx.trans (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

end UV.MovingChargedDepth.Maximal
