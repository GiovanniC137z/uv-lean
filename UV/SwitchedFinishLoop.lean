import UV.SwitchedFinishDisplays

/-! Cancellation of a constant one-form on the closed four-segment loop. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff


/-- B is the averaged one-form on each segment and b the common base-point
value. The input oscillation bound is the Lipschitz estimate in the combined
spatial, time and harmonic variables. -/
theorem loop_probe_oscillation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z : Fin 4 → X) (B : Fin 4 → X →L[ℝ] ℝ) (b : X →L[ℝ] ℝ)
    (C h r : ℝ) (hz : ∑ i, z i = 0)
    (hosc : ∀ i, ‖B i - b‖ ≤ C * ((∑ j, ‖z j‖) + (2 * h + 2 * r))) :
    |∑ i, B i (z i)| ≤ C * ((∑ j, ‖z j‖) ^ 2 + (2 * h + 2 * r) * ∑ j, ‖z j‖) := by
  have hc : (∑ i, B i (z i)) = ∑ i, (B i - b) (z i) := by
    simp only [ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib, ← map_sum, hz,
      map_zero, sub_zero]
  rw [hc, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  apply (Finset.sum_le_sum (g := fun i => C * ((∑ j, ‖z j‖) + (2 * h + 2 * r)) *
    ‖z i‖) (fun i _ => (B i - b).le_of_opNorm_le (hosc i) (z i))).trans
  rw [← Finset.mul_sum]
  exact le_of_eq (by ring)

/-- Version integrated over the segment parameter. A metric state tracks space,
time and harmonic depth. The distance hypothesis bounds motion along the
quadrilateral by its perimeter plus the two time and depth windows. -/
theorem loop_probe_integral {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MetricSpace Y] (z : Fin 4 → X) (B : Y → X →L[ℝ] ℝ) (y : Y)
    (γ : Fin 4 → ℝ → Y) {C : ℝ≥0} (h r : ℝ) (hz : ∑ i, z i = 0)
    (lip : LipschitzWith C B)
    (hγ : ∀ i t, t ∈ Icc (0:ℝ) 1 → dist (γ i t) y ≤ (∑ j, ‖z j‖) + (2*h+2*r))
    (hi : ∀ i, IntegrableOn (fun t => B (γ i t) (z i)) (Icc (0:ℝ) 1)) :
    |∑ i, ∫ t in Icc (0:ℝ) 1, B (γ i t) (z i)| ≤
      C * ((∑ j, ‖z j‖) ^ 2 + (2 * h + 2 * r) * ∑ j, ‖z j‖) := by
  rw [← integral_finset_sum Finset.univ (fun i _ => hi i), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have ib := (integrable_finset_sum Finset.univ (fun i _ => hi i)).norm
  apply (integral_mono_ae ib (integrable_const
    (C * ((∑ j, ‖z j‖) ^ 2 + (2 * h + 2 * r) * ∑ j, ‖z j‖))) ?_).trans
  · simp [Real.volume_real_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  apply loop_probe_oscillation z (fun i => B (γ i t)) (B y) C h r hz
  intro i
  rw [← dist_eq_norm]
  exact (lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hγ i t ht) C.coe_nonneg)

end UV.ClosedReturn
