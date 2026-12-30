import UV.MovingSeamMaxAllowance

/-! Summarize the two genuine small-time estimates. All constants are uniform over the dyadic grid and over bounded measurable nonnegative tests of the initial radius. -/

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
namespace Probe
variable (P : Probe)

theorem charged_variance {C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hσ : Small σ) (he : P.agrees σ)
    (hn : Fourth (neutralGroundPairLaw t) P.H.f (C*t^2)) :
    Variation f.marginalLaw (edgeLaw f ht) P.H.f σ t (t * P.correction f σ t C) := by
  intro g m b
  refine (replace_bound f ht hC (test_small P.H) hn m b).trans ?_
  rw [P.bracket ht _ he,weight_integral f m b]
  exact P.correct_scale f ht (weighted_sq f m b hσ) (P.remainder_le (localWeight_le f m b))

theorem tick_le (ht : 0 < T) (m : ℕ) : tick T m ≤ T :=
  div_le_self ht.le (one_le_pow₀ (by norm_num))

theorem rates (ht : 0 < T) (hσ : Small σ) (he : P.agrees σ) :
    ∃ (C : ℝ) (δ : ℕ → ℝ), 0 ≤ C ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ m, Variation f.marginalLaw (edgeLaw f (tick_pos ht m)) P.H.f σ
      (tick T m) (tick T m * δ m) ∧
      Fourth (edgeLaw f (tick_pos ht m)) P.H.f (C * (tick T m)^2) := by
  obtain ⟨D,hD,hd⟩ := P.neutral_fourth T
  refine ⟨exp (T*|a.e-energy|)*f.C^2*D,fun m => P.correction f σ (tick T m) D,
    by positivity, P.correction_zero f ht σ D,fun m => ?_⟩
  have h := hd _ (tick_pos ht m) (tick_le ht m)
  exact ⟨P.charged_variance f _ hD hσ he h,
    charged_fourth f _ (tick_le ht m) (test_small P.H) h⟩

end Probe

end UV.MovingChargedDepth.Maximal
