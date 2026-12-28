import UV.ZeroTwistLaw
import UV.ZeroPeriodicRest

/-! Antiperiodic thermal spinors on the Euclidean carrier. A
positive matrix law at all nonzero frequencies would in particular
hold on the sequence (n+3/2)·2π/β. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
variable (D : ChordFrame) {L : ℝ} (hL : 0 < L) (θ : V) (s e : ℝ)

variable (C : RestCircle D) {m κ : ℝ} (hm : 0 < m) (hκ : 0 < κ)
  (hs : s ≠ 0) (he : e ≠ 0)

def thermalShift := twist D C (1/2)

theorem twice_thermal :
    D.mom C.t = thermalShift D C + thermalShift D C := by
  rw [C.axial,thermalShift,twist,axis,axis,←add_smul]
  congr 1
  ring

def thermalSamples : AxisSamples D (thermalShift D C) :=
  samples D C (shift:=1/2) (by norm_num)

def thermalLaw (μ : Measure DepthPoint) (m : ℝ) :=
  weighted μ (spinWeight D hL (thermalShift D C) s e m)

include hs he

theorem thermal_rest (μ : Measure DepthPoint) [IsProbabilityMeasure μ] (hμ : RapidDepth μ) :
    ¬ PositiveRest D (Real.sqrt_pos.mpr hκ) (thermalShift D C) s e hm
      (thermalSamples D C) (thermalLaw D (Real.sqrt_pos.mpr hκ) s e C μ m) := by
  have hc := twist_controlled D (Real.sqrt_pos.mpr hκ) (thermalShift D C) s e hm C.t
    (twice_thermal D C)
  letI : IsProbabilityMeasure (thermalLaw D (Real.sqrt_pos.mpr hκ) s e C μ m) :=
    weighted_probability μ hμ _ hc
  exact no_rest_law D _ _ s e C hm (thermalSamples D C) _ μ
    (weighted_dominates μ hμ _ hc) (weighted_moment μ hμ _ hc 15) hs he

theorem strict_thermal (μ : Measure DepthPoint) [IsProbabilityMeasure μ] (hμ : StrictTip μ) :
    ¬ PositiveRest D (Real.sqrt_pos.mpr hκ) (thermalShift D C) s e hm
      (thermalSamples D C) (thermalLaw D (Real.sqrt_pos.mpr hκ) s e C μ m) :=
  thermal_rest D s e C hm hκ hs he μ (strict_rapid μ hμ)

theorem fixed_thermal (r : DepthPoint) {σ : ℝ} (hσ : 0 < σ) :
    let h := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hσ) r.property.1)
    ¬ PositiveRest D h (thermalShift D C) s e hm (thermalSamples D C)
      (thermalLaw D h s e C (Measure.dirac r) m) :=
  thermal_rest D s e C hm (div_pos (sq_pos_of_pos hσ) r.property.1) hs he _ (depth_atom r)

end UV.RelativeSpectrum