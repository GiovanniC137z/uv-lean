import UV.ZeroCarrierWave
import UV.ZeroRayModes

/-! The flat four-torus of period 2πR for R ≥ 1. Slot zero remains the Euclidean carrier, and the two spatial directions are unit coordinate vectors. -/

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

def radius (R : ℝ) := max R 1

def pitch (R : ℝ) := (radius R)⁻¹

theorem one_radius (R : ℝ) : 1 ≤ radius R := le_max_right _ _

theorem radius_pos (R : ℝ) : 0 < radius R := zero_lt_one.trans_le (one_radius R)

theorem pitch_pos (R : ℝ) : 0 < pitch R := inv_pos.mpr (radius_pos R)

def boxCell (R : ℝ) := UV.RelativeSoft.cube (pitch_pos R)

theorem cube_grid (R : ℝ) (k : TorusMode) : (boxCell R).mom k = boxMomentum (pitch R) k := rfl

theorem cube_spacing {R : ℝ} (hR : 1 ≤ R) :
    (∀ k, (boxCell R).mom k = boxMomentum R⁻¹ k) ∧
      ∀ i, (boxCell R).basis i = (2*π*R) • (osAxis i).val := by
  have h : pitch R = R⁻¹ := by simp only [pitch,radius,max_eq_left hR]
  refine ⟨fun k => by rw [cube_grid,h],fun i => ?_⟩
  change boxBasis (pitch_pos R) i = _
  simp [boxBasis,Module.Basis.isUnitSMul_apply,osAxis,h,div_inv_eq_mul]

def timeOne : TorusMode := fun i => if i=0 then 1 else 0

theorem time_mesh (R : ℝ) : (boxCell R).mom timeOne = pitch R • (osAxis 0).val := by
  rw [cube_grid]
  ext i
  simp [boxMomentum,ChargedDirichlet.modeVector,timeOne,osAxis,EuclideanSpace.single_apply]

theorem space_mesh (R : ℝ) (j : ℕ) :
    (boxCell R).mom (rayMode j) = (j / radius R : ℝ) • (osAxis 1).val := by
  rw [cube_grid,pitch,ray_mode,externalQ,locked_ray]

def magneticCircle (R : ℝ) (j : ℕ) : CarrierCircle (boxCell R) where
  t := timeOne
  p := rayMode (j+1)
  ht := by simp [timeOne]
  hp := by simp [rayMode]
  spatial := fun h => by
    have he := congrFun h 1
    simp [rayMode] at he
  perpendicular := by
    rw [space_mesh,time_mesh,real_inner_smul_left,real_inner_smul_right]
    simp [osAxis,EuclideanSpace.inner_single_left]
  β := 2*π*radius R
  period := mul_pos (by positivity) (radius_pos _)
  base := by
    rw [time_mesh,norm_smul,(osAxis 0).property,mul_one,Real.norm_of_nonneg (pitch_pos R).le]
    unfold pitch
    have hr := radius_pos R
    field_simp
  u := osAxis 2
  timeOrth := by
    rw [time_mesh,real_inner_smul_left]
    simp [osAxis,EuclideanSpace.inner_single_left]
  spaceOrth := by
    rw [space_mesh,real_inner_smul_left]
    simp [osAxis,EuclideanSpace.inner_single_left]

theorem cube_polarization (R : ℝ) (j : ℕ) :
    (magneticCircle R j).u = lockedUnit softTransverse :=
  (locked_axis heatSectorCoordinates_transverse).symm

end UV.RelativeSoft.FlatPhoton