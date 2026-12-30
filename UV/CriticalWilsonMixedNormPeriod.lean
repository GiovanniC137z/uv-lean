import UV.CriticalWilsonMixedNormRay

/-! Pass moment envelopes through the full periodization without replacing a sum of lifts by a diagonal approximation. -/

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

def spread (D : ChordFrame) (f : Sample → V → V → ℝ≥0∞) (X : Sample) (x y : V) :=
  ∑' w : NormalReciprocalLattice D.basis, f X x ((w:V)+(y-x))

structure LiftCap (p σ : ℝ) (c : ℝ≥0∞) (f : Sample → V → V → ℝ≥0∞) : Prop where
  meas : Measurable fun a : Sample × V × V => f a.1 a.2.1 a.2.2
  cap : ∀ x z, Cap μ₄ p (fun X => f X x z) (c * ENNReal.ofReal (shell σ z))

variable {c : ℝ≥0∞} {f : Sample → V → V → ℝ≥0∞}

theorem LiftCap.periodic (a : LiftCap p σ c f) :
    Measurable fun b : Sample × V × V => spread D f b.1 b.2.1 b.2.2 := by
  apply Measurable.ennreal_tsum
  intro w
  exact a.meas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_const.add ((measurable_snd.comp measurable_snd).sub
      (measurable_fst.comp measurable_snd)))))

include hp in
theorem LiftCap.cell (a : LiftCap p σ c f) (x y : V) :
    Cap μ₄ p (fun X => spread D f X x y) (c * coat D.basis σ (y-x)) := by
  unfold spread coat
  rw [←ENNReal.tsum_mul_left]
  exact sum (K:=fun X (w : NormalReciprocalLattice D.basis) => f X x ((w:V)+(y-x))) hp
    (fun w => a.cap _ _)


end UV.CriticalWilson.MixedNorm
