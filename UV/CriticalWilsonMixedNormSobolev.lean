import UV.CriticalWilsonMixedNormGradient
import UV.CriticalWilsonMixedNormCompact

/-! One real random bound for the actual input gradient, uniformly on any prescribed charge interval and compact family of smooth shifts. The scale is sharp in the charge range. -/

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

include n in
theorem sobolev :
    ∃ C : ℝ, 0<C ∧ ∀ {r σ K : ℝ}, 0<r → r≤1 → 0<σ → σ≤1 → 0≤K →
      let Y := capY D s r σ U K
      Measurable Y ∧ (∀ X, 0 ≤ Y X) ∧
      (∀ p : ℝ, 2 ≤ p → MemLp Y (ENNReal.ofReal p) μ₄ ∧
        eLpNorm Y (ENNReal.ofReal p) μ₄ ≤ ENNReal.ofReal (C*√p*scale r σ K/σ^3)) ∧
      ∀ (X : Sample) {e : ℝ}, |e|≤K → ∀ {A : V → V}, ShiftBound A U →
        (∀ (i : Fin 4) (x y : SpinPoint),
          HasDerivAt (shiftedEntry D.basis σ e (field D s r X + A) i x y)
            (axisDerivative D.basis σ e (field D s r X + A) i x y) 0) ∧
        (gradientSquare D σ e (field D s r X + A))^((2:ℝ)⁻¹) ≤ ENNReal.ofReal (Y X) := by
  obtain ⟨C,c,b⟩ := y_moments D s n
  refine ⟨C,c,?_⟩
  intro r σ K hr r1 hs h1 k Y
  have j : Measurable Y := y_meas D hr r1 hs s h1 n k
  refine ⟨j,fun X => y_nn D s X U K,?_,?_⟩
  · intro p h
    have a := Cap.norm (v:=Y) (b hr r1 hs h1 k h) (by linarith)
    exact ⟨⟨j.aestronglyMeasurable,lt_of_le_of_lt a ENNReal.ofReal_lt_top⟩,a⟩
  · intro X e he A a
    constructor
    · obtain ⟨B,h⟩ := uniform D (FlatPhoton.smooth D s hr X) (FlatPhoton.periodic D s r X)
      exact fun i x y => shifted_derivative e i x y D.basis hs h1 (h.add a)
    · apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ)<2)).mp
      rw [ENNReal.rpow_inv_rpow (by norm_num),ENNReal.rpow_two]
      exact gradient D hr r1 hs s h1 X U K he a


end UV.CriticalWilson.MixedNorm
