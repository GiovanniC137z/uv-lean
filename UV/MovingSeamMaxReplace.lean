import UV.MovingSeamMaxExchange

/-! Tested one-sided displacement comparison under the charged law. The near-endpoint measure is exactly the charged marginal. -/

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

theorem swap_point {g : ℝ → ℝ} (m : Measurable g) (b : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (x y z : ℝ) :
    f.f x * f.f y * (g x * z^2) ≤
      (localWeight f g m b).f x * z^2 + f.C * (|move f.f x y| * z^2) := by
  have hc := (mul_le_of_le_one_right (f.cap x).1 (b x).2).trans (f.cap x).2
  have h := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self (f.f y - f.f x))
      (mul_nonneg (f.cap x).1 (b x).1)).trans
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) (sq_nonneg z)
  simp only [localWeight,move]
  linarith only [h]

theorem replace_bound {C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hφ : Small φ)
    (hn : Fourth (neutralGroundPairLaw t) φ (C*t^2))
    {g : ℝ → ℝ} (m : Measurable g) (b : ∀ x, g x ∈ Icc (0:ℝ) 1) :
    (∫ q, g q.1 * (move φ q.1 q.2)^2 ∂edgeLaw f ht) ≤
      tiltFactor a t * ((∫ q, (localWeight f g m b).f q.1 *
        (move φ q.1 q.2)^2 ∂neutralGroundPairLaw t) + t * swapLoss f t C) := by
  letI := neutral_ground_pair_probability ht
  have hH : Small (fun q : ℝ × ℝ => g q.1 * (move φ q.1 q.2)^2) :=
    ((small_interval m b).comp measurable_fst).mul (hφ.move.pow 2)
  have hG := ((ratio_small f).comp (measurable_fst (β:=ℝ))).mul ((ratio_small f).comp measurable_snd)
  have h1 := ((((test_small (localWeight f g m b)).comp measurable_fst).mul
    (hφ.move.pow 2)).integrable (neutralGroundPairLaw t))
  have h2 := (((ratio_small f).move.abs.mul (hφ.move.pow 2)).integrable (neutralGroundPairLaw t)).const_mul f.C
  refine (compare_edge f ht hH (fun q => mul_nonneg (b _).1 (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left ?_ (tiltFactor_pos a t).le)
  refine (integral_mono ((hG.mul hH).integrable _) (h1.add'' h2)
    (fun q => swap_point f m b _ _ _)).trans ?_
  rw [integral_add h1 h2]
  exact add_le_add le_rfl (swap_bound f ht hC hφ hn)

theorem weight_integral {g : ℝ → ℝ} (m : Measurable g) (b : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (σ : ℝ → ℝ) :
    (∫ x, (localWeight f g m b).f x * (σ x)^2 ∂law) =
    ∫ x, g x * (σ x)^2 ∂f.marginalLaw := by
  rw [charged_marginal]
  simp only [localWeight,mul_assoc]

end UV.MovingChargedDepth.Maximal
