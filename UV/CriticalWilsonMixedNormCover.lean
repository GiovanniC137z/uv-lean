import UV.CriticalWilsonMixedNormLift
import UV.CriticalWilsonMixedNormFinite

/-! All charges and deterministic shifts are dominated on the same sample, for every lift and every pair of spin rows. -/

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

include hr r1 hs h1 in
theorem front_cover {e : ℝ} (he : |e|≤K) (a : ShiftBound A U) (i j : Fin 4) :
    ‖entrySlope σ e (field D s r X + A) x z i j u‖ₑ ≤ front D s r σ U K u X x z := by
  let W := variation D s r σ U u X x z
  obtain ⟨H,f,h⟩ := variation_bdd D hr r1 hs s h1 u X U
  have wn : W ≠ ⊤ := ne_top_of_le_ne_top f (h x z)
  have b : |slopeChord (field D s r X + A) x z u| ≤ grow σ z * W.toReal := by
    have c := shifted_slope D hr r1 hs s h1 u x z X a
    rw [Real.enorm_eq_ofReal_abs] at c
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (grow_pos _ _).le ENNReal.toReal_nonneg)).mp
    rw [ENNReal.ofReal_mul (grow_pos _ _).le,ENNReal.ofReal_toReal wn]
    exact c
  have n := (abs_nonneg e).trans he
  have l := ENNReal.toReal_nonneg (a:=W)
  have g := grow_pos σ z
  have bound : |e| * |slopeChord (field D s r X + A) x z u| ≤
      (σ⁻¹ + K*W.toReal)*grow σ z := by
    apply (mul_le_mul he b (abs_nonneg _) n).trans
    rw [add_mul]
    nlinarith only [mul_nonneg (inv_nonneg.mpr hs.le) g.le]
  have q := entry_local hs u x z i j (le_add_of_nonneg_right (by positivity)) bound
  rw [←ofReal_norm_eq_enorm]
  apply (ENNReal.ofReal_le_ofReal q).trans_eq
  rw [ENNReal.ofReal_mul (shell_pos hs _).le,ENNReal.ofReal_mul slope_price_pos.le,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul n,ENNReal.ofReal_toReal wn]
  rfl

include hr r1 hs h1 in
theorem front_bdd (U K : ℝ) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ x z,
      front D s r σ U K u X x z ≤ ENNReal.ofReal (shell σ z)*L := by
  obtain ⟨H,f,h⟩ := variation_bdd D hr r1 hs s h1 u X U
  refine ⟨ENNReal.ofReal slopePrice*(ENNReal.ofReal σ⁻¹+ENNReal.ofReal K*H),?_,?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top f⟩)
  exact fun x z => mul_le_mul_left' (mul_le_mul_left' (add_le_add le_rfl
    (mul_le_mul_left' (h x z) _)) _) _


end UV.CriticalWilson.MixedNorm
