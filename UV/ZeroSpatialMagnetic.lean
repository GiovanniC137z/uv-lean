import UV.ZeroConnectedLattice
import UV.ZeroThermalNative
import UV.ZeroThermalRiemann

/-! Finite-volume magnetic obstruction for every positive heat width and mass. The spatial wave is rounded on each box and the charge interval is taken only after the volume has been fixed. -/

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

local instance instZeroSpatialMagneticMeasurableSpaceEuclideanPlaneMomentum : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instZeroSpatialMagneticBorelSpaceEuclideanPlaneMomentum : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

variable {a m : ℝ} (ha : 0<a) (hm : 0<m)
include ha hm

theorem directed_limit {t : ℝ} (ht : 0<t) (i : Beam) :
    Tendsto (fun R => pitch R ^4 * directedSum a m t R i) atTop
      (𝓝 (-4 * ∫ k,heatWidthNativeResponse m a k (signedTransfer t i))) := by
  rw [←thermal_integral hm ha]
  exact shifted_grid pitch_zero (.of_forall pitch_pos) (beam_limit ht i) hm ha softTransverse

theorem negative_witness :
    ∃ t : ℝ, 0<t ∧ ∀ᶠ R : ℝ in atTop,
      witnessMode (sampledCircle t R) ha false 0 m < 0 := by
  obtain ⟨t,ht,h₁,h₂⟩ := positive_pair hm ha
  have hn (i : Beam) : ∀ᶠ R in atTop, directedSum a m t R i < 0 := by
    have h : 0 < ∫ k,heatWidthNativeResponse m a k (signedTransfer t i) := by
      rcases i with ⟨b,s⟩
      cases b <;> cases s <;> simp [signedTransfer,signedTarget] <;> assumption
    filter_upwards [(directed_limit ha hm ht i).eventually_lt_const
      (mul_neg_of_neg_of_pos (by norm_num) h)] with R hR
    exact neg_of_mul_neg_right hR (pow_pos (pitch_pos R) 4).le
  refine ⟨t,ht,?_⟩
  filter_upwards [eventually_all.mpr hn] with R hR
  rw [witness_trace ha hm]
  have h : (∑ i : Beam, 1/4 * directedSum a m t R i) < 0 :=
    Finset.sum_neg (fun i _ => mul_neg_of_pos_of_neg (by norm_num) (hR i))
      Finset.univ_nonempty
  exact add_neg h h

theorem spatial_magnetic :
    ∀ᶠ R : ℝ in atTop,
      (∀ i, (boxCell R).basis i = (2*π*R) • (osAxis i).val) ∧
      ∃ C : CarrierCircle (boxCell R), C.u = osAxis 2 ∧ C.β = 2*π*R ∧
        0 < spatialSq C ∧
        ∀ s : ℝ, s ≠ 0 → ∀ᶠ e in 𝓝[≠] (0:ℝ),
          ¬ magneticPositive C (heatPhoton C ha ha s e false m) := by
  obtain ⟨t,_,he⟩ := negative_witness ha hm
  filter_upwards [eventually_ge_atTop (1:ℝ),he] with R hR hn
  refine ⟨(cube_spacing hR).2,sampledCircle t R,rfl,?_,spatial_positive _,?_⟩
  · change 2*π*radius R = _
    rw [radius,max_eq_left hR]
  · intro s hs
    exact magnetic_test _ ha ha hm s false 0 hs hn.ne'

end UV.RelativeSoft.FlatPhoton