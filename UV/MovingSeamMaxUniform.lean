import UV.MovingSeamMaxQuadratic

/-! The first derivative remainder is uniform over measurable endpoint multipliers of a given size. No smoothness of the multiplier is needed. -/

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

def cap := (test_small P.H).bound.choose

theorem cap_nonneg : 0 ≤ P.cap := (test_small P.H).bound.choose_spec.1

theorem capped (r : ℝ) : P.H.f r ≤ P.cap :=
  (le_abs_self _).trans ((test_small P.H).bound.choose_spec.2 _)

def loss (t C : ℝ) :=
  2 * (C*P.cap*‖P.defect t‖) + C * ‖P.squared.defect t‖ +
    C * P.squared.cap * ‖identity.defect t‖

theorem remainder_le {H : Test} {C : ℝ} (hC : ∀ r, H.f r ≤ C) :
    P.remainder t H ≤ P.loss t C := by
  have h : 0 ≤ C := (H.nn 0).trans (hC _)
  have h1 := P.error_le (times H P.H) (C*P.cap)
    (fun x => mul_le_mul (hC x) (P.capped _) (P.H.nn _) h) t
  have h2 := P.squared.error_le H C hC t
  have h3 := identity.error_le (times H P.squared.H) (C*P.squared.cap)
    (fun x => mul_le_mul (hC _) (P.squared.capped _) (P.squared.H.nn _) h) t
  unfold remainder loss
  linarith only [(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h3).1]

theorem loss_zero (ht : 0 < T) (C : ℝ) :
    Tendsto (fun m => P.loss (tick T m) C) atTop (𝓝 0) := by
  have h1 := (P.defect_zero ht).const_mul (C*P.cap)
  have h2 := (P.squared.defect_zero ht).const_mul C
  have h3 := (identity.defect_zero ht).const_mul (C*P.squared.cap)
  simpa only [loss,mul_zero,add_zero] using (((h1.const_mul 2).add h2).add h3)

end Probe

end UV.MovingChargedDepth.Maximal
