import UV.ZeroRestLaw

/-! Specialization to the periodic spin structure, using the
ordinary determinant and precisely the joint law used for the
measured photon. The harmonic carrier zero mode remains fixed. -/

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

def periodicSamples (C : RestCircle D) : AxisSamples D 0 := by
  have hz : twist D C 0 = 0 := by simp [twist,axis]
  exact hz ▸ samples D C (shift:=0) le_rfl

include C hs he

theorem periodic_rest (μ : Measure DepthPoint) [IsProbabilityMeasure μ] (hμ : RapidDepth μ) :
    ¬ PositiveRest D (Real.sqrt_pos.mpr hκ) 0 s e hm (periodicSamples D C)
      (tilted D μ κ m s e) := by
  letI := tilted_probability D μ hμ hκ hm s e
  exact no_rest_law D _ 0 s e C hm (periodicSamples D C) _ μ
    (tilted_dominates D μ hμ hκ hm s e) (tilted_moment D μ hμ hκ hm s e 15) hs he

theorem strict_rest (μ : Measure DepthPoint) [IsProbabilityMeasure μ] (hμ : StrictTip μ) :
    ¬ PositiveRest D (Real.sqrt_pos.mpr hκ) 0 s e hm (periodicSamples D C)
      (tilted D μ κ m s e) :=
  periodic_rest D s e C hm hκ hs he μ (strict_rapid μ hμ)

theorem fixed_rest (r : DepthPoint) {σ : ℝ} (hσ : 0 < σ) :
    ¬ PositiveRest D (Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hσ) r.property.1)) 0
      s e hm (periodicSamples D C) (tilted D (Measure.dirac r) (σ^2/r.val) m s e) :=
  periodic_rest D s e C hm (div_pos (sq_pos_of_pos hσ) r.property.1) hs he _ (depth_atom r)

end UV.RelativeSpectrum