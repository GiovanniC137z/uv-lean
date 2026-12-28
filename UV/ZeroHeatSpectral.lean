import UV.ZeroHeatRapid
import UV.ZeroCarrierResponse

/-! Spectral rigidity for the fixed-depth heat-link determinant.
The probe at spatial wave number k is separated from both real
carrier quadratures. No zero-frequency measurement enters. -/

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

variable {D} (C : CarrierCircle D) {r a m : ℝ} (hr : 0 < r) (ha : 0 < a)
  (hm : 0 < m) (s e : ℝ) (b : Bool)

def heatPhoton (m : ℝ) (n : ℕ) :=
  (heatMeasured (separated C n false b) hr ha s e m +
   heatMeasured (separated C n true b) hr ha s e m) / 2

include hm

theorem heat_photon_rapid (N : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |heatPhoton C hr ha s e b m n - (sampleSq C n + spatialSq C)⁻¹| ≤ K * sampleSq C n ^ (-N) := by
  obtain ⟨K,hK,h⟩ := rapid_heat D hr ha hm s e (spatial_positive C).le N
  refine ⟨K,hK,?_⟩
  filter_upwards [(sample_unbounded C).eventually (eventually_ge_atTop 1)] with n hn
  have ha := abs_le.mp (h (sampleSq C n) hn (separated C n false b))
  have hc := abs_le.mp (h (sampleSq C n) hn (separated C n true b))
  unfold heatPhoton
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem heat_photon_spectral :
    SpectralConclusion C (heatPhoton C hr ha s e b m) := by
  refine ⟨fun N _ => heat_photon_rapid C hr ha hm s e b N,?_⟩
  intro ρ hs hi rep
  have h t := heat_third_moment D hr ha hm s e (spatial_positive C).le
    (sampleSq C) (sample_unbounded C) (fun n => separated C n t b)
  have he : Tendsto (fun n => (sampleSq C n)^3 *
      (heatPhoton C hr ha s e b m n - (sampleSq C n + spatialSq C)⁻¹)) atTop (𝓝 0) := by
    have hp := ((h false).add (h true)).div_const 2
    rw [zero_add,zero_div] at hp
    exact hp.congr (fun n => by unfold heatPhoton; ring)
  simp_rw [rep] at he
  have hr := UV.RevisionSpectrum.sampled_photon_spectral_rigidity ρ (spatialSq C)
    (spatial_positive C).le hs (sampleSq C) (sample_positive C) (sample_monotone C)
    (sample_unbounded C) hi he
  refine ⟨hr,fun n => ?_⟩
  rw [rep,hr,integral_dirac]

end UV.RelativeSoft.FlatPhoton