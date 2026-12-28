import UV.ZeroPhysicalCube
import UV.ZeroMagneticWaves

/-! Choose a strictly nonzero spatial reciprocal label approaching a small fixed spatial transfer. The carrier label stays at the first nonzero harmonic. -/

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

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left ..) tendsto_id

theorem pitch_zero : Tendsto pitch atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp radius_top

def target (t R : ℝ) := ⌊t*radius R⌋₊

def sampledCircle (t R : ℝ) := magneticCircle R (target t R)

theorem mesh_round {t : ℝ} (ht : 0<t) :
    Tendsto (fun R : ℝ => ((target t R+1:ℕ):ℝ)/radius R) atTop (𝓝 t) := by
  have hu : Tendsto (fun R => t+pitch R) atTop (𝓝 t) := by
    simpa using pitch_zero.const_add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun R => ?_) (fun R => ?_)
  · rw [le_div_iff₀ (radius_pos R),Nat.cast_succ]
    exact (Nat.lt_floor_add_one (t*radius R)).le
  · have hr := radius_pos R
    rw [div_le_iff₀ hr,Nat.cast_succ,add_mul,pitch,inv_mul_cancel₀ hr.ne']
    exact add_le_add (Nat.floor_le (mul_pos ht hr).le) le_rfl

def signedTarget (t : ℝ) (b : Bool) := if b then t else -t

theorem side_limit {t : ℝ} (ht : 0<t) (b : Bool) :
    Tendsto (fun R => (boxCell R).mom (side (sampledCircle t R) 0 b)) atTop
      (𝓝 (signedTarget t b • (osAxis 1).val)) := by
  have h₀ : Tendsto (fun R => (boxCell R).mom timeOne) atTop (𝓝 (0:V)) := by
    simp_rw [time_mesh]
    simpa using pitch_zero.smul (tendsto_const_nhds (x:=(osAxis 0).val))
  have h₁ : Tendsto (fun R => (boxCell R).mom (rayMode (target t R+1))) atTop
      (𝓝 (t • (osAxis 1).val)) := by
    simp_rw [space_mesh]
    exact (mesh_round ht).smul tendsto_const_nhds
  have he (R) : carrier (sampledCircle t R) 0 = timeOne := one_smul ℕ timeOne
  have he' (R) : (sampledCircle t R).p = rayMode (target t R+1) := rfl
  cases b
  · simpa only [side,Bool.false_eq_true,if_false,he,he',ChordFrame.sub,zero_sub,
      signedTarget,neg_smul] using h₀.sub h₁
  · simpa only [side,if_true,he,he',momentum_add,zero_add,signedTarget] using h₀.add h₁

def signedTransfer (t : ℝ) (i : Beam) := signedTarget (signedTarget t i.1) i.2

theorem beam_limit {t : ℝ} (ht : 0<t) (i : Beam) :
    Tendsto (fun R => (beams (sampledCircle t R) 0 i : V)) atTop
      (𝓝 (heatSectorCoordinates (softRayMomentum (signedTransfer t i)))) := by
  rw [locked_ray]
  rcases i with ⟨b,s⟩
  cases s
  · have he (R) := congrArg Subtype.val (beams_opposite (sampledCircle t R) 0 (b,true))
    change Tendsto (fun R => (beams (sampledCircle t R) 0 (opposite (b,true)) : V)) _ _
    simp_rw [he]
    simpa only [beams,momentum_value,if_true,Submodule.coe_neg,signedTransfer,
      signedTarget,Bool.false_eq_true,if_false,neg_smul] using (side_limit ht b).neg
  · simpa only [beams,momentum_value,if_true,signedTransfer,signedTarget] using side_limit ht b

end UV.RelativeSoft.FlatPhoton