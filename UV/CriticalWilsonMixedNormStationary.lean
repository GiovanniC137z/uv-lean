import UV.CriticalWilsonMixedNormSobolev

/-! On a fixed compact charge interval the reference scale is exactly the square root of σ⁻² + r⁻² + σ r⁻³. -/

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

include hr hs k in
theorem charge_range : scale r σ K ≤ max 1 K * scale r σ 1 := by
  let w := max 1 K
  have a : 1 ≤ w := le_max_left ..
  have b : K ≤ w := le_max_right ..
  apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans a) (scale_nn r σ 1))
  change (scale r σ K)^2 ≤ (w*_)^2
  rw [scale,scale,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    one_pow,one_mul,mul_add (w^2)]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ a))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k b _) (by positivity))

include n k in
theorem fixed_range :
    ∃ C : ℝ, 0<C ∧ ∀ {r σ p : ℝ}, 0<r → r≤1 → 0<σ → σ≤1 → 2≤p →
      eLpNorm (capY D s r σ U K) (ENNReal.ofReal p) μ₄ ≤
        ENNReal.ofReal (C*√p/σ^3*√((σ⁻¹)^2+(r⁻¹)^2+σ/r^3)) := by
  obtain ⟨C,c,b⟩ := sobolev D s n
  refine ⟨C*max 1 K,mul_pos c (lt_of_lt_of_le zero_lt_one (le_max_left ..)),?_⟩
  intro r σ p hr r1 hs h1 hp
  apply (((b hr r1 hs h1 k).2.2.1 p hp).2).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (charge_range hr hs k) (by positivity : 0 ≤ C*√p))
    (by positivity : 0 ≤ σ^3)).trans_eq
  rw [scale,one_pow,one_mul,←add_assoc]
  ring


end UV.CriticalWilson.MixedNorm
