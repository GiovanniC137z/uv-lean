import UV.ContinueSeamSelectionGround
import UV.NeutralTipLatticeScaling

/-! All Wilson moments on the charged-pair preparation on the actual
reciprocal spatial lattice. Mixed endpoint preparations use the neutral
ground vector divided by the charged ground vector, with finite square
mean under the charged stationary distribution. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter UV.CollarEigenmode UV.MovingChargedDepth
open UV.NeutralTipCharge UV.NeutralTipMaxwell UV.SectorPlane
open scoped ENNReal

def seamMixedReadout (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  |r ^ 2 * UV.OpticalCurrentCone.neutralProfile r / u r|

theorem seam_mixed_readout_nonneg (u : ℝ → ℝ) (r : ℝ) : 0 ≤ seamMixedReadout u r :=
  abs_nonneg _

theorem seam_mixed_readout_aestronglyMeasurable {j E : ℝ} {u g : ℝ → ℝ}
    (hU : NormalizedDirichletMode j E u g) : AEStronglyMeasurable (seamMixedReadout u) (radialLaw u) := by
  have mu : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hU.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have m : AEStronglyMeasurable (seamMixedReadout u) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    simpa only [seamMixedReadout, Real.norm_eq_abs, id_eq] using
      ((((measurable_id.pow_const 2).mul UV.OpticalCurrentCone.neutral_profile_normalized.1).aemeasurable.div
        mu.aemeasurable).aestronglyMeasurable).norm
  exact m.mono_ac (withDensity_absolutelyContinuous _ _)

/-- The mixed endpoint density costs exactly the square norm of the
regular neutral wave, hence one under the normalized charged law. -/
theorem seam_mixed_readout_L2 {j E : ℝ} {u g : ℝ → ℝ}
    (hU : NormalizedDirichletMode j E u g) (hp : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < u r) :
    Integrable (fun r => seamMixedReadout u r ^ 2) (radialLaw u) ∧
    (∫ r, seamMixedReadout u r ^ 2 ∂radialLaw u) = 1 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hsame : μ = (volume : Measure ℝ).restrict (Ioo 0 1) := restrict_Ioo_eq_restrict_Ioc.symm
  have hu : AEStronglyMeasurable u μ := (hU.cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hd : AEMeasurable (fun r => ENNReal.ofReal (u r ^ 2)) μ := (hu.aemeasurable.pow_const 2).ennreal_ofReal
  have hbase := UV.OpticalCurrentCone.neutral_profile_normalized
  have hi : Integrable (fun r : ℝ => r ^ 4 * UV.OpticalCurrentCone.neutralProfile r ^ 2) μ := by
    rw [hsame]
    exact hbase.2.2.2.1
  have he : (fun r => (ENNReal.ofReal (u r ^ 2)).toReal • (seamMixedReadout u r ^ 2)) =ᵐ[μ]
      (fun r => r ^ 4 * UV.OpticalCurrentCone.neutralProfile r ^ 2) := by
    rw [hsame]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    unfold seamMixedReadout
    rw [sq_abs, div_pow]
    field_simp [(hp r hr).ne']
  have hii : Integrable (fun r => seamMixedReadout u r ^ 2) (radialLaw u) := by
    rw [radialLaw, integrable_withDensity_iff_integrable_smul₀' hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact hi.congr he.symm
  refine ⟨hii, ?_⟩
  rw [radialLaw, integral_withDensity_eq_integral_toReal_smul₀ hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_congr_ae he, hsame]
  exact hbase.2.2.2.2

/-- The measured Wilson half-variance is integrable at every integer
moment on the same charged radial mode and normalized isotropic Gaussian
heat sample, on any full-rank reciprocal spatial torus. -/
theorem seam_pair_wilson_moments {u : ℝ → ℝ} [IsProbabilityMeasure (radialLaw u)]
    (hmom : ∀ n : ℝ, 0 ≤ n → Integrable (fun r => r ^ (-n)) (radialLaw u))
    (A : ReciprocalCoordinates) {κ V : ℝ} (hk : 0 < κ) (hV : 0 < V) (n : ℕ) :
    Integrable (fun p : ℝ × Spatial => latticeHeatChord A V p.1 p.2 ^ n)
      ((radialLaw u).prod (heatStepLaw κ)) := by
  letI := heat_step_probability hk
  obtain ⟨⟨B,hB,upper⟩, _⟩ := lattice_chord_scaling A hV
  let G (y : Spatial) := (B * (1 + ‖y‖ ^ 3)) ^ n
  have hG : Integrable G (heatStepLaw κ) := by
    rw [show G = fun y => B ^ n * (1 + ‖y‖ ^ 3) ^ n from funext fun y => mul_pow ..]
    apply Integrable.const_mul _ _
    simp_rw [add_pow, one_pow, ← pow_mul, mul_assoc]
    apply integrable_finset_sum
    intro k _
    simpa only [one_mul] using (heat_step_moments hk (3 * (n - k))).mul_const (n.choose k : ℝ)
  have hF := (hmom ((n : ℝ) / 2) (by positivity)).mul_prod hG
  have hs : ∀ᵐ r ∂radialLaw u, r ∈ Ioc (0 : ℝ) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  apply hF.mono' ((lattice_heat_chord_measurable A V).pow_const n).aestronglyMeasurable
  have hps : ∀ᵐ p ∂(radialLaw u).prod (heatStepLaw κ), (p.1 : ℝ) ∈ Ioc 0 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).2
      (hs.mono (fun r hr => ae_of_all (heatStepLaw κ) fun _ => hr))
  filter_upwards [hps] with p hp
  have h₀ := lattice_heat_chord_nonneg A hV p.1 p.2
  have hroot : 0 < sqrt p.1 := sqrt_pos.2 hp.1
  have hh : latticeHeatChord A V p.1 p.2 ≤ (sqrt p.1)⁻¹ * (B * (1 + ‖p.2‖ ^ 3)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hroot, mul_comm]
    exact upper p.1 hp p.2
  change ‖latticeHeatChord A V p.1 p.2 ^ n‖ ≤ _
  rw [Real.norm_of_nonneg (pow_nonneg h₀ n)]
  refine (pow_le_pow_left₀ h₀ hh n).trans_eq ?_
  rw [mul_pow, sqrt_eq_rpow, ← rpow_neg hp.1.le, ← rpow_natCast (p.1 ^ (-(1 / 2 : ℝ))) n,
    ← rpow_mul hp.1.le]
  change _ = p.1 ^ (-((n : ℝ) / 2)) * G p.2
  rw [show -(1 / 2 : ℝ) * (n : ℝ) = -((n : ℝ) / 2) by ring]

end UV.SeamAngular
