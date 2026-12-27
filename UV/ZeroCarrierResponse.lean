import UV.ZeroMeasuredSpectrum
import UV.ZeroCarrierShape

/-! At fixed nonzero spatial momentum the scalar Fourier
covariance is one half the sum of the two real variances. This
choice does not presuppose equality of the quadratures. -/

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

variable {D} (C : CarrierCircle D) (μ : Measure DepthPoint) [IsProbabilityMeasure μ]
  {κ m : ℝ} (hμ : RapidDepth μ) (hκ : 0 < κ) (hm : 0 < m) (s e : ℝ) (b : Bool)

def photon (κ m s e : ℝ) (b : Bool) (n : ℕ) :=
  (measured D μ κ m s e (separated C n false b) +
    measured D μ κ m s e (separated C n true b)) / 2

def SpectralConclusion (G : ℕ → ℝ) : Prop :=
  (∀ N : ℝ, 0 < N → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    |G n - (sampleSq C n + spatialSq C)⁻¹| ≤ K * sampleSq C n ^ (-N)) ∧
  ∀ ρ : Measure ℝ, (∀ᵐ z ∂ρ, 0 ≤ z) →
    (∀ n, Integrable (fun z => (sampleSq C n + z)⁻¹) ρ) →
    (∀ n, G n = ∫ z, (sampleSq C n + z)⁻¹ ∂ρ) →
    ρ = Measure.dirac (spatialSq C) ∧ ∀ n, G n = (sampleSq C n + spatialSq C)⁻¹

include hμ hκ hm

theorem photon_rapid (N : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      |photon C μ κ m s e b n - (sampleSq C n + spatialSq C)⁻¹| ≤ K * sampleSq C n ^ (-N) := by
  obtain ⟨K,hK,h⟩ := rapid_measured D μ hμ hκ hm s e (spatial_positive C).le N
  refine ⟨K,hK,?_⟩
  filter_upwards [(sample_unbounded C).eventually (eventually_ge_atTop 1)] with n hn
  have ha := abs_le.mp (h (sampleSq C n) hn (separated C n false b))
  have hc := abs_le.mp (h (sampleSq C n) hn (separated C n true b))
  unfold photon
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem measured_photon :
    SpectralConclusion C (photon C μ κ m s e b) := by
  refine ⟨fun N _ => photon_rapid C μ hμ hκ hm s e b N,?_⟩
  intro ρ hs hi rep
  have h t := measured_third_moment D μ hμ hκ hm s e (spatial_positive C).le
    (sampleSq C) (sample_unbounded C) (fun n => separated C n t b)
  have he : Tendsto (fun n => (sampleSq C n)^3 *
      (photon C μ κ m s e b n - (sampleSq C n + spatialSq C)⁻¹)) atTop (𝓝 0) := by
    have hp := ((h false).add (h true)).div_const 2
    rw [zero_add,zero_div] at hp
    exact hp.congr (fun n => by unfold photon; ring)
  simp_rw [rep] at he
  have hr := UV.RevisionSpectrum.sampled_photon_spectral_rigidity ρ (spatialSq C)
    (spatial_positive C).le hs (sampleSq C) (sample_positive C) (sample_monotone C)
    (sample_unbounded C) hi he
  refine ⟨hr,fun n => ?_⟩
  rw [rep,hr,integral_dirac]

end UV.RelativeSoft.FlatPhoton