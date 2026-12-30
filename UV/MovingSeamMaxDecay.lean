import UV.MovingSeamMaxInverse

/-! The exponential mark and its derivative both gain every inverse power of 1+b. The same marginal cost works for both. -/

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

def mark (b : ℝ) := exponential (-b) 0

def markSlope (b r : ℝ) := (mark b).H.f r * (-b)

theorem mark_read (b : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    (mark b).H.f r = exp (-b*r) := by
  rw [(mark b).read r hr]
  simp only [mark,exponential,add_zero]

theorem mark_c (b : ℝ) : Continuous (mark b).H.f := exp_cont _ _

theorem mark_agrees (b : ℝ) : (mark b).agrees (markSlope b) := exp_agrees _ _

theorem mark_small (b : ℝ) : Small (markSlope b) :=
  (test_small _).mul (constant _)

def spatialDecay (b : ℝ) (N : ℕ) := ((1+b)^N)⁻¹

theorem spatialDecay_pos (hb : 0 ≤ b) (N : ℕ) : 0 < spatialDecay b N := by
  unfold spatialDecay
  positivity

theorem mark_moment (hb : 0 ≤ b) (N : ℕ) (hs : 0 < s)
    (h : ∀ r ∈ Ioo (0:ℝ) 1, |φ r| ≤ (1+b)*exp (-b*r)) :
    moment f.marginalLaw φ s ≤ (spatialDecay b N)^s * markBudget f s N := by
  have hd : 0 < ((N+1:ℕ):ℝ)*s := by positivity
  have hi := ((inverse_finite f hd).const_mul ((markConst N)^s)).const_mul ((spatialDecay b N)^s)
  unfold markBudget moment
  rw [←integral_const_mul,←integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun r => Real.rpow_nonneg (abs_nonneg _) _) hi ?_
  filter_upwards [charged_interior f] with r hr
  have hx := hr.1
  have h₀ := markConst_pos N
  have he : |φ r| ≤ spatialDecay b N * (markConst N * (r^(N+1))⁻¹) :=
    (h r hr).trans (mark_point hb N hr)
  refine (Real.rpow_le_rpow (abs_nonneg _) he hs.le).trans_eq ?_
  rw [Real.mul_rpow (spatialDecay_pos hb _).le (by positivity),
    Real.mul_rpow h₀.le (by positivity),Real.inv_rpow (by positivity),abs_of_pos hx,
    Real.rpow_neg hx.le,Real.rpow_natCast_mul hx.le]

theorem both_decay (hb : 0 ≤ b) (N : ℕ) (hs : 0 < s) :
    moment f.marginalLaw (mark b).H.f s ≤ (spatialDecay b N)^s * markBudget f s N ∧
    moment f.marginalLaw (markSlope b) s ≤ (spatialDecay b N)^s * markBudget f s N := by
  constructor
  · apply mark_moment f hb N hs
    intro r hr
    rw [mark_read b hr,abs_of_pos (exp_pos _)]
    exact le_mul_of_one_le_left (exp_nonneg _) (le_add_of_nonneg_right hb)
  apply mark_moment f hb N hs
  intro r hr
  rw [markSlope,mark_read b hr,abs_mul,abs_neg,abs_of_nonneg hb,abs_of_pos (exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (exp_nonneg _)

end UV.MovingChargedDepth.Maximal
