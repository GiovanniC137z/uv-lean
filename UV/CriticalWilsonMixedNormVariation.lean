import UV.CriticalWilsonMixedNormLine

/-! Moment bound for the endpoint readout at its natural scale. The deterministic shift and all four components share a single bound. -/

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

def readPrice (D : ChordFrame) (s r σ U p : ℝ) :=
  fieldBound D s r p + √(σ/r^3)*(4*(cost (chordCost D s)*√p)) + 2*U

include hr n in
theorem read_nn : 0 ≤ readPrice D s r σ U p := by
  have a := field_nn D (p:=p) hr s
  have b := cost_pos (chordCost D s)
  unfold readPrice
  positivity

include hr r1 hs h1 in
theorem variation_meas (U : ℝ) :
    Measurable fun b : Sample × V × V => variation D s r σ U u b.1 b.2.1 b.2.2 := by
  apply Measurable.add _ measurable_const
  refine (ray_meas D hr s measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)).add (measurable_const.mul ?_)
  exact Finset.measurable_sum _ fun j _ => (measurable_bend D hr r1 hs s h1 u j).enorm

include hr r1 hs h1 hp n in
theorem variation_cap :
    Cap μ₄ p (fun X => variation D s r σ U u X x z) (ENNReal.ofReal (readPrice D s r σ U p)) := by
  have a := field_nn D (p:=p) hr s
  have b := cost_pos (chordCost D s)
  rw [readPrice,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add a (by positivity),ENNReal.ofReal_mul (sqrt_nonneg _)]
  exact ((ray_cap D hr r1 s hp x z).add ((bend_cap D hr r1 hs s hp h1 u x z).mul _
    (zero_le_one.trans hp)) hp).add (Cap.const _ _) hp


end UV.CriticalWilson.MixedNorm
