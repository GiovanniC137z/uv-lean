import UV.CriticalWilsonExponentialRate

/-! The two radial powers in the shrinking-charge estimate and the change of the larger cost at α = 2. -/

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

theorem small_power (h : B.α ≤ 2) (ρ : ℝ) :
    power B.α 0 ρ = min (-(B.α/2)) (ρ+(B.α/2-3)/2) := by
  unfold power
  rw [sub_zero,min_eq_right (show ρ+(B.α/2-3)/2 ≤ ρ-1 by linarith)]

theorem small_rate (h : B.α ≤ 2) (ρ : ℝ) :
    rate B.α ρ = min (3*B.α) (7*B.α-6+4*ρ) / 3 := by
  have a := B.hα
  rw [rate,gain,small_power B h]
  congr 1
  rcases le_total (-(B.α/2)) (ρ+(B.α/2-3)/2) with j|j
  · rw [min_eq_left j,min_eq_left (by linarith),min_eq_left (by linarith)]
  rw [min_eq_right j]
  congr 1
  ring

theorem fourth (t : DepthPoint) (k : 0 ≤ K) (ρ : ℝ) :
    scale t.val (B.σ t) (K*t.val^ρ)^4 ≤
      (2*radiusCost K)^4*t.val^(4*power B.α 0 ρ) := by
  apply (pow_le_pow_left₀ (scale_nn ..) (scale_radius B t k ρ) 4).trans_eq
  unfold radiusAt
  rw [mul_one,← mul_assoc,mul_pow,←Real.rpow_mul_natCast t.property.1.le]
  push_cast
  rw [mul_comm (power ..)]

theorem shrinking (h : B.α ≤ 2) (t : DepthPoint) (ρ : ℝ) :
    scale t.val (B.σ t) (t.val^ρ)^4 ≤ (2*radiusCost 1)^4 *
      (t.val^(-2*B.α) + t.val^(4*ρ+B.α-6)) := by
  have p := t.property.1
  have q := fourth B t zero_le_one ρ
  rw [one_mul,small_power B h] at q
  apply q.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases min_choice (-(B.α/2)) (ρ+(B.α/2-3)/2) with u|u
  · rw [u,show 4 * -(B.α/2) = -2*B.α by ring]
    exact le_add_of_nonneg_right (by positivity)
  rw [u,show 4*(ρ+(B.α/2-3)/2)=4*ρ+B.α-6 by ring]
  exact le_add_of_nonneg_left (by positivity)


end UV.CriticalWilson.Exponential
