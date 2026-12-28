import UV.ZeroSampleAxis
import UV.ZeroMagneticWaves

/-! The witness with spatial label one and carrier label one. All four signed frequencies are orthogonal to the same transverse unit and have squared norm 2/R². -/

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

open UV.MarkedRay UV.HeatMaxwell UV.CellSpectrum

def firstWave (i : Beam) (R : ℝ) : V := beams (sampledCircle 0 R) 0 i

theorem first_circle (R : ℝ) : sampledCircle 0 R = magneticCircle R 0 := by
  simp [sampledCircle,target]

theorem first_powers (R : ℝ) :
    sampleSq (sampledCircle 0 R) 0 = pitch R^2 ∧
      spatialSq (sampledCircle 0 R) = pitch R^2 := by
  rw [first_circle,sampleSq,spatialSq]
  have ht : (magneticCircle R 0).t=timeOne := rfl
  have hp : (magneticCircle R 0).p=rayMode 1 := rfl
  rw [ht,hp,time_mesh,space_mesh,norm_smul,norm_smul,(osAxis 0).property,(osAxis 1).property]
  simp [one_div,Real.norm_eq_abs,pitch]

theorem first_geometry (i : Beam) (R : ℝ) :
    ‖firstWave i R‖ = sqrt (pitch R^2 + pitch R^2) ∧
      ⟪firstWave i R,(lockedUnit softTransverse).val⟫ = 0 := by
  let C := sampledCircle 0 R
  have hp : C.u=lockedUnit softTransverse := cube_polarization R _
  rw [←hp]
  have he : pitch R^2 + pitch R^2 = sampleSq C 0 + spatialSq C :=
    congrArg₂ (·+·) (first_powers R).1.symm (first_powers R).2.symm
  rw [he]
  rcases i with ⟨b,s⟩
  have h := orientation_norm C 0 (!s) b
  have h' := orientation_orth C 0 (!s) b
  cases s <;> simpa [firstWave,beams,momentum_value,C,orientation] using And.intro h h'

theorem first_soft (i : Beam) :
    Tendsto (firstWave i) atTop (𝓝 0) ∧ ∀ R,pitch R ≤ ‖firstWave i R‖ := by
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [fun R => (first_geometry i R).1]
    simpa using ((pitch_zero.pow 2).add (pitch_zero.pow 2)).sqrt
  · intro R
    rw [(first_geometry i R).1]
    exact Real.le_sqrt (pitch_pos R).le (by positivity) |>.mpr (le_add_of_nonneg_right (sq_nonneg _))

end UV.RelativeSoft.FlatPhoton