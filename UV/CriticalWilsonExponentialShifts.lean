import UV.CriticalWilsonExponentialSpend

/-! From the integrated gradient to translation costs on the same point and with the same charge. -/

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

variable {t : DepthPoint} {X : Sample} {u e C : ℝ}

def event (B : Chords) (K ρ C : ℝ) (t : DepthPoint) : Set Sample :=
  {X | C * liftRadius t.val (rate B.α ρ) * scale t.val (B.σ t) (K*t.val^ρ) / (B.σ t)^3 ≤
    capY B.D B.s t.val (B.σ t) 0 (K*t.val^ρ) X}

theorem event_meas (t : DepthPoint) (k : 0 ≤ K) (ρ C : ℝ) :
    MeasurableSet (event B K ρ C t) := by
  have p := t.property.1
  exact measurableSet_le measurable_const
    (y_meas B.D p t.property.2 (B.pos t) B.s (B.small t) le_rfl (by positivity))

theorem shifts (a : B.Readout 1 t X u) (k : 0 ≤ K) (g : 0 < rate B.α ρ)
    (hc : 0 < C) (hX : X ∉ event B K ρ C t) (he : e ∈ window K ρ t) :
    ShiftCost a.p e B.m ((B.m⁻¹*C)*radius B K ρ t/a.p.σ^3) := by
  let Y := capY B.D B.s t.val (B.σ t) 0 (K*t.val^ρ) X
  have h : gradientSquare B.D a.p.σ e a.p.F.A ≤ ENNReal.ofReal Y ^ 2 := by
    rw [a.width,a.same]
    have d := gradient B.D t.property.1 t.property.2 (B.pos t) B.s (B.small t) X 0
      (K*t.val^ρ) he ShiftBound.zero
    rw [show (fun _ : V => (0 : V)) = (0 : V → V) from rfl,add_zero] at d
    exact d
  have s := translations a.p e B.m h B.hm (y_nn _ _ _ _ _)
  have b : Y ≤ C * liftRadius t.val (rate B.α ρ) *
      scale t.val (B.σ t) (K*t.val^ρ) / (B.σ t)^3 := le_of_not_ge hX
  have l := B.pos t
  have m := B.hm
  intro i r d
  apply (s i r d).trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg r)
  rw [a.width]
  have y : Y ≤ C*radius B K ρ t/(B.σ t)^3 := by
    rw [mul_assoc] at b
    exact b.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (above B t k g).2 hc.le) (by positivity))
  exact (mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ B.m⁻¹)).trans_eq (by ring)


end UV.CriticalWilson.Exponential
