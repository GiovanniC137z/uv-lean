import UV.CriticalWilsonExponentialRate

/-! The integrated derivative controls the deficit throughout the shrinking charge interval, outside a single measurable exceptional set. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.Exponential

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.CellSpectrum UV.ChargeGrowth UV.HeatLinkDeterminant
open UV.CriticalWilson.Chords UV.CriticalWilson.MixedNorm
attribute [local instance] Measure.Subtype.measureSpace
variable (B : Chords) {l : ℕ} (v w : Fin l → SpinSpace B.D.basis)
variable {K ρ ε : ℝ}

def radius (B : Chords) (K ρ : ℝ) (t : DepthPoint) :=
  radiusAt K (2*liftRadius t.val (rate B.α ρ)) t.val B.α 0 ρ

theorem above (t : DepthPoint) (k : 0≤K) (g : 0 < rate B.α ρ) :
    1 ≤ radius B K ρ t ∧
    liftRadius t.val (rate B.α ρ) * scale t.val (B.σ t) (K*t.val^ρ) ≤ radius B K ρ t := by
  have h := lift_two g t
  constructor
  · exact (one_le_inv₀ (B.pos t)).mpr (B.small t) |>.trans
      (B.width_radius t k (by linarith : 1 ≤ 2*liftRadius t.val (rate B.α ρ)))
  apply (mul_le_mul_of_nonneg_left (scale_radius B t k ρ)
    (by linarith : 0 ≤ liftRadius t.val (rate B.α ρ))).trans_eq
  unfold radius radiusAt
  ring

theorem spend_radius (t : DepthPoint) (K : ℝ) (g : 0 < rate B.α ρ) :
    spend (B.σ t) (radius B K ρ t) ≤
      (256*spendCost K)*t.val^rate B.α ρ := by
  have h := lift_two g t
  apply (B.charge_spending t (by linarith : 1 ≤ 2*liftRadius t.val (rate B.α ρ)) K 0 ρ).trans_eq
  rw [mul_assoc,show gain B.α 0 ρ = 3*rate B.α ρ by unfold rate;ring,
    lift_cost t.property.1]
  ring

theorem gain_radius (t : DepthPoint) (K : ℝ) (g : 0 < rate B.α ρ) {c : ℝ} (hc : 0 < c) :
    (c/(256*spendCost K))*t.val^(-rate B.α ρ) ≤ c/spend (B.σ t) (radius B K ρ t) := by
  have p := t.property.1
  have q := B.pos t
  rw [Real.rpow_neg p.le,div_eq_mul_inv c, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hc.le (by unfold spend; positivity) (spend_radius B t K g)


end UV.CriticalWilson.Exponential
