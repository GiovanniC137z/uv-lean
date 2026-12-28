import UV.ZeroReturnLimit
import UV.ZeroSampleAxis
import UV.ZeroHeatMagnetic

/-! The observable direction derivative is a convergent sum of real contact-minus-bubble traces with one quarter on each directed beam. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

set_option maxHeartbeats 1200000

open UV.ContinueCurvatureGaussian UV.MaxwellTranslation UV.ResumeCurvatureRawIdentity

open UV.MarkedRay UV.HeatMaxwell UV.ThermalTrace UV.CellSpectrum

variable {a m : ℝ} (ha : 0<a) (hm : 0<m) (t R : ℝ) (d : Bool)

def directedSum (a m t R : ℝ) (i : Beam) :=
  ∑' k,thermalResponse m a softTransverse
    (beams (sampledCircle t R) 0 i) (boxMomentum (pitch R) k)

include hm in
theorem direction_trace :
    directionResponse (separated (sampledCircle t R) 0 d false) ha m =
      ∑ i : Beam, 1/4 * directedSum a m t R i := by
  let C := sampledCircle t R
  let F := separated C 0 d false
  have hq : Summable (fun k => normalPacketWeight ((boxCell R).mom k)) := by
    obtain ⟨_,_,H⟩ := packet_per_volume
    simp_rw [cube_grid]
    exact (H _ (pitch_pos R) (inv_le_one_of_one_le₀ (one_radius R))).1
  have h₁ := response_limit (boxCell R) ha (probe F) (profile_regular F).2
    (profile_regular F).1 hm (fun _ => C.u) (beams C 0) (weights d) (probe_plane C 0 d)
  have h₂ := real_response_limit C 0 d softTransverse (cube_polarization R (target t R))
    ha hq hm
  have he := tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp h₁) h₂
  simpa only [cube_grid,directedSum,directionResponse,C,F] using he

include hm in
theorem witness_trace :
    witnessMode (sampledCircle t R) ha false 0 m =
      (∑ i : Beam, 1/4 * directedSum a m t R i) +
      (∑ i : Beam, 1/4 * directedSum a m t R i) := by
  rw [witnessMode,direction_trace ha hm,direction_trace ha hm]

end UV.RelativeSoft.FlatPhoton