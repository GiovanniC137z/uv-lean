import UV.MovingSeamMaxNeutralFourth
import UV.MovingSeamMaxDomination

/-! Uniform fourth moment on a bounded slab after comparison with the neutral law. -/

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

theorem ratio_cap : 0 ≤ f.C := (f.cap 0).1.trans (f.cap 0).2

theorem ratio_product (x y : ℝ) : f.f x*f.f y ≤ f.C^2 := by
  rw [sq]
  exact mul_le_mul (f.cap _).2 (f.cap _).2 (f.cap _).1 (ratio_cap f)

theorem charged_fourth {C : ℝ} (ht : 0 < t) (hT : t ≤ T) (hφ : Small φ)
    (hn : Fourth (neutralGroundPairLaw t) φ (C*t^2)) :
    Fourth (edgeLaw f ht) φ (exp (T*|a.e-energy|)*f.C^2*C*t^2) := by
  letI := neutral_ground_pair_probability ht
  have hF : Small (fun q : ℝ × ℝ => (move φ q.1 q.2)^4) := hφ.move.pow 4
  have hG := ((ratio_small f).comp (measurable_fst (β:=ℝ))).mul ((ratio_small f).comp measurable_snd)
  have hU : tiltFactor a t ≤ exp (T*|a.e-energy|) := exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left (le_abs_self _) ht.le).trans
      (mul_le_mul_of_nonneg_right hT (abs_nonneg _)))
  have hm := integral_mono ((hG.mul hF).integrable (neutralGroundPairLaw t))
    ((hF.integrable _).const_mul (f.C^2)) (fun q =>
      mul_le_mul_of_nonneg_right (ratio_product f _ _) (by positivity))
  rw [integral_const_mul] at hm
  refine (compare_edge f ht hF (fun _ => by positivity)).trans ?_
  have hh := hm.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg f.C))
  have hj := integral_nonneg (μ:=neutralGroundPairLaw t) (fun q : ℝ × ℝ =>
    mul_nonneg (mul_nonneg (f.cap q.1).1 (f.cap q.2).1) (by positivity : 0 ≤ (move φ q.1 q.2)^4))
  exact (mul_le_mul hU hh hj (exp_nonneg _)).trans_eq (by ring)

end UV.MovingChargedDepth.Maximal
