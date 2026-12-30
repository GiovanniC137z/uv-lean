import UV.MovingSeamMaxDecay

/-! Uniform spatial and oscillation costs. Dependence on the fixed charged ground preparation is explicit. Neither b nor ν enters the constants. -/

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
variable {b ν d : ℝ} {N : ℕ}

def spacePrice (s : ℝ) (N : ℕ) :=
  (2:ℝ)^s * ((prefixConstant s * (√M.T)^s + 1) * markBudget f s N)

def variationPrice (s : ℝ) (N : ℕ) :=
  CWeight.coefficient s * (√M.T)^s * markBudget f s N

theorem spacePrice_nn (hs : 2 ≤ s) (N : ℕ) : 0 ≤ spacePrice f M s N := by
  have hh := prefixConstant_pos hs
  have hm := markBudget_nn f s N
  unfold spacePrice
  positivity

theorem variationPrice_nn (hs : 2 ≤ s) (N : ℕ) : 0 ≤ variationPrice f M s N :=
  mul_nonneg (mul_nonneg (CWeight.coefficient_pos hs).le (by positivity)) (markBudget_nn ..)

theorem spatial_mark (hs : 2 ≤ s) (N : ℕ) (hb : 0 ≤ b) :
    MomentLE (f.charged M.ht) s (spaceMax M (mark b).H.f)
      ((spatialDecay b N)^s * spacePrice f M s N) := by
  have hh := prefixConstant_pos hs
  obtain ⟨h1,h2⟩ := both_decay f hb N (by linarith : 0 < s)
  refine (spatial f M (mark b) hs (mark_c _) (mark_small _) (mark_agrees _)).weaken ?_
  unfold initialBudget spacePrice
  have hp : 0 ≤ prefixConstant s * (√M.T)^s := by positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 hp) h1)
    (by positivity : 0 ≤ (2:ℝ)^s)).trans_eq (by ring)

theorem oscillating_mark (w : CWeight M.T) (hs : 2 ≤ s) (N : ℕ) (hb : 0 ≤ b) :
    MomentLE (f.charged M.ht) s (w.oscillation M (mark b).H.f)
      ((spatialDecay b N)^s * variationPrice f M s N) := by
  have h := (both_decay f hb N (by linarith : 0 < s)).2
  refine (w.maximal f M (mark b) hs (mark_c _) (mark_small _) (mark_agrees _)).weaken ?_
  have hp : 0 ≤ CWeight.coefficient s * (√M.T)^s :=
    mul_nonneg (CWeight.coefficient_pos hs).le (by positivity)
  exact (mul_le_mul_of_nonneg_left h hp).trans_eq (by unfold variationPrice;ring)

end UV.MovingChargedDepth.Maximal
