import UV.ZeroHeatSpectral
import UV.RevisionMagneticReadoutTest

/-! A deterministic test at any one nonzero thermal sample suffices.
The detector acts on the connected unnormalized spatial curl. -/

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

open UV.CellSpectrum

variable {D} (C : CarrierCircle D) {r a m : ℝ} (hr : 0 < r) (ha : 0 < a)
  (hm : 0 < m) (s : ℝ) (b : Bool) (n : ℕ)

def directionResponse {q : ℝ} (F : Standing D q) (ha : 0 < a) (m : ℝ) :=
  (connected (fun t => (scalarDet D ha (probe F) m t : ℂ))).re

def witnessMode (m : ℝ) :=
  directionResponse (separated C n false b) ha m +
    directionResponse (separated C n true b) ha m

def magneticPositive (G : ℕ → ℝ) :=
  ∃ ρ : Measure ℝ, (∀ᵐ z ∂ρ, 0 ≤ z) ∧ (∀ n, Integrable (fun z => (sampleSq C n+z)⁻¹) ρ) ∧
    ∀ n, spatialSq C * G n = ∫ z, (sampleSq C n+z)⁻¹ ∂ρ

include hm

theorem weak_heat_change (hs : s ≠ 0) (hw : witnessMode C ha b n m ≠ 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), heatPhoton C hr ha s e b m n ≠ (sampleSq C n + spatialSq C)⁻¹ := by
  let A := fun d e => (connected (shiftedPartition (separated C n d b) hr ha s e m)).re
  have h (d) : Continuous (A d) :=
    Complex.continuous_re.comp (connected_continuous (separated C n d b) hr ha hm s)
  have H : A false 0 + A true 0 ≠ 0 := by
    simpa only [A,zero_coupling] using (show witnessMode C ha b n m ≠ 0 from hw)
  have hn : ∀ᶠ e in 𝓝 (0:ℝ), A false e + A true e ≠ 0 :=
    ((h false).add (h true)).continuousAt.eventually_ne H
  filter_upwards [nhdsWithin_le_nhds hn,self_mem_nhdsWithin] with e he he'
  change e ≠ 0 at he'
  let q := sqrt (sampleSq C n+spatialSq C)
  have hq : q^2 = sampleSq C n+spatialSq C :=
    Real.sq_sqrt (add_nonneg (sample_positive C n).le (spatial_positive C).le)
  have hstep : fieldResponse q r s ≠ 0 := mul_ne_zero hs (response_positive (separated C n false b) r).ne'
  have h₁ (d) : heatMeasured (separated C n d b) hr ha s e m - (sampleSq C n + spatialSq C)⁻¹ =
      e^2*fieldResponse q r s^2*A d e := by
    have h' := heat_defect (separated C n d b) hr ha hm s e
    change _ - (q^2)⁻¹ = _ at h'
    rw [hq] at h'
    exact h'
  intro heq
  apply (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he') (pow_ne_zero 2 hstep)) he)
  rw [mul_add,←h₁,←h₁]
  unfold heatPhoton at heq
  linarith

theorem magnetic_rigidity (e : ℝ) (H : magneticPositive C (heatPhoton C hr ha s e b m)) :
    ∀ n, heatPhoton C hr ha s e b m n = (sampleSq C n + spatialSq C)⁻¹ := by
  obtain ⟨ρ,pos,integ,mag⟩ := H
  let w := ENNReal.ofReal (spatialSq C)⁻¹
  let μ := w • ρ
  have hs : ∀ᵐ z ∂μ, 0≤z := Measure.ae_smul_measure pos w
  have hi (j) : Integrable (fun z => (sampleSq C j+z)⁻¹) μ :=
    (integ j).smul_measure ENNReal.ofReal_ne_top
  have eq (j) : heatPhoton C hr ha s e b m j = ∫ z, (sampleSq C j+z)⁻¹ ∂μ := by
    rw [show μ = w • ρ from rfl,integral_smul_measure,←mag]
    simp [w,ENNReal.toReal_ofReal (inv_nonneg.mpr (spatial_positive C).le),smul_eq_mul,
      inv_mul_cancel_left₀ (spatial_positive C).ne']
  exact ((heat_photon_spectral C hr ha hm s e b).2 μ hs hi eq).2

theorem magnetic_test (hs : s ≠ 0) (hw : witnessMode C ha b n m ≠ 0) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), ¬ magneticPositive C (heatPhoton C hr ha s e b m) :=
  (weak_heat_change C hr ha hm s b n hs hw).mono fun e h H =>
    h (magnetic_rigidity C hr ha hm s b e H n)

end UV.RelativeSoft.FlatPhoton