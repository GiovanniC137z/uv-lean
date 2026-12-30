import UV.CriticalWilsonExponentialExpectation
import UV.CriticalWilsonExponentialRoom

/-! A marked heat kernel costs only a polynomial before averaging, even for arbitrary finite open minors. -/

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

theorem marked (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (t : DepthPoint) (X : Sample) (u e x : ℝ) (J : Sample → ℂ)
      (E : Set Sample) (a : B.Readout 1 t X u),
      (X ∉ E → a.p.Room B.m e (x-1)) →
      ‖B.priced v w J n t e X‖ ≤ C*B.bill t*t.val^costPower B.α 1 (Point.reach n) *
        (majorant (u^Point.reach n) ‖J X‖ x + exp (3*x)*E.indicator (1 : Sample → ℝ) X) := by
  obtain ⟨A,ha,d⟩ := Point.source_high B.hm v w n
  let k := Point.reach n
  refine ⟨A*4^k,by positivity,?_⟩
  intro t X u e x J E a h
  have p := t.property.1
  have b := B.bill_pos t
  have j := zero_le_one.trans a.one
  have r : a.p.Room B.m e (if X ∈ E then 0 else x-1) := by
    split
    · exact a.p.no_gain e
    exact h ‹_›
  rw [priced,norm_mul,←a.source v w]
  apply (mul_le_mul_of_nonneg_right (d a.p e _ r) (norm_nonneg _)).trans
  rw [a.bare,B.scale_pow a]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (average_young (pow_nonneg j k) (norm_nonneg (J X)) E X) (by positivity))
  unfold k
  exact le_of_eq (by ring)


end UV.CriticalWilson.Exponential
