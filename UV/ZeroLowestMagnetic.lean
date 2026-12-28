import UV.ZeroFirstWaves
import UV.ZeroRotationFirst
import UV.ZeroConnectedLattice

/-! Magnetic obstruction with both first-mode labels exactly as in the manuscript. This specializes the uniform charged quadrature estimate to the connected zero-coupling second variation. -/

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

open UV.HeatMaxwell UV.HeatRotation UV.ThermalTrace UV.CellSpectrum

variable {a m : ℝ} (ha : 0<a) (hm : 0<m)
include ha hm

theorem first_directed (i : Beam) :
    ∀ᶠ R in atTop, directedSum a m 0 R i < 0 := by
  have h := soft_sign ha hm pitch_pos (fun R => inv_le_one_of_one_le₀ (one_radius R))
    pitch_zero (first_soft i).1 (first_soft i).2 (fun R => (first_geometry i R).2)
  filter_upwards [h] with R hR
  simpa only [add_zero] using hR 0

theorem first_magnetic :
    ∀ᶠ R : ℝ in atTop,
      (∀ i, (boxCell R).basis i = (2*π*R) • (osAxis i).val) ∧
      let C := magneticCircle R 0
      C.u= osAxis 2 ∧ C.β = 2*π*R ∧ sampleSq C 0=(R⁻¹)^2 ∧ spatialSq C=(R⁻¹)^2 ∧
        ∀ s : ℝ,s≠0 → ∀ᶠ e in 𝓝[≠] (0:ℝ),
          ¬ magneticPositive C (heatPhoton C ha ha s e false m) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr (first_directed ha hm)] with R hR hn
  have he : pitch R=R⁻¹ := by rw [pitch,radius,max_eq_left hR]
  have hh := first_powers R
  rw [first_circle,he] at hh
  refine ⟨(cube_spacing hR).2,rfl,?_,hh.1,hh.2,?_⟩
  · change 2*π*radius R = _
    rw [radius,max_eq_left hR]
  · intro s hs
    apply magnetic_test _ ha ha hm s false 0 hs
    rw [←first_circle,witness_trace ha hm]
    have h : (∑ i : Beam, 1/4 * directedSum a m 0 R i) < 0 :=
      Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (by norm_num) (hn i))
        Finset.univ_nonempty
    exact (add_neg h h).ne

end UV.RelativeSoft.FlatPhoton