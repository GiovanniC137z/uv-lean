import UV.CriticalWilsonMixedNormLift

/-! Keep the electric charge range inside the derivative scale. Setting K = r^λ gives the shrinking window and taking K = 1 gives the fixed reference scale. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
variable (h1 : σ≤1) (u : UnitVector V) (x z : V)
open UV.RelativeSoft.Chord
variable (X : Sample) {A : V → V} {U : ℝ}
variable {K : ℝ} (n : 0 ≤ U) (k : 0 ≤ K)

def scale (r σ K : ℝ) := √((σ⁻¹)^2+K^2*((r⁻¹)^2+σ/r^3))

theorem scale_nn (r σ K : ℝ) : 0 ≤ scale r σ K := sqrt_nonneg _

include hr hs in
theorem scale_parts (K : ℝ) :
    σ⁻¹ ≤ scale r σ K ∧ K*r⁻¹ ≤ scale r σ K ∧ K*√(σ/r^3) ≤ scale r σ K := by
  have s : scale r σ K ^ 2 = (σ⁻¹)^2+K^2*((r⁻¹)^2+σ/r^3) :=
    sq_sqrt (by positivity)
  refine ⟨le_of_sq_le_sq ?_ (scale_nn ..),le_of_sq_le_sq ?_ (scale_nn ..),
    le_of_sq_le_sq ?_ (scale_nn ..)⟩
  · rw [s]
    exact le_add_of_nonneg_right (by positivity)
  · rw [s,mul_pow,mul_add]
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    exact le_add_of_nonneg_right (by positivity)
  · rw [s,mul_pow,sq_sqrt (by positivity),mul_add]
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    exact le_add_of_nonneg_left (by positivity)

def scalePrice (D : ChordFrame) (s U : ℝ) :=
  slopePrice*(1+fieldPrice D s+4*cost (chordCost D s)+2*U)

include n in
theorem scale_pos : 0 < scalePrice D s U := by
  have := cost_pos (chordCost D s)
  have := field_pos D s
  exact mul_pos slope_price_pos (by positivity)

include hr r1 hs hp n k in
theorem front_scale : frontPrice D s r σ U K p ≤ scalePrice D s U * √p * scale r σ K := by
  obtain ⟨a,b,c⟩ := scale_parts hr hs K
  have e := scale_nn r σ K
  have f : 1 ≤ √p := by simpa using Real.sqrt_le_sqrt hp
  have g := le_mul_of_one_le_left e f
  have y : K ≤ scale r σ K :=
    (le_mul_of_one_le_right k ((one_le_inv₀ hr).mpr r1)).trans b
  have v := mul_le_mul_of_nonneg_left b (mul_nonneg (field_pos D s).le (sqrt_nonneg p))
  have w := mul_le_mul_of_nonneg_left c (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (cost_pos (chordCost D s)).le) (sqrt_nonneg p))
  have z := mul_le_mul_of_nonneg_left (y.trans g) (by positivity : (0:ℝ) ≤ 2*U)
  rw [frontPrice,scalePrice,mul_assoc slopePrice,mul_assoc slopePrice]
  apply mul_le_mul_of_nonneg_left _ slope_price_pos.le
  rw [readPrice,fieldBound,div_eq_mul_inv]
  linarith only [a.trans g,v,w,z]


end UV.CriticalWilson.MixedNorm
