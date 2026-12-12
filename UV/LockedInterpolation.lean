import UV.LockedDepthTail
import UV.KernelInterpolation

/-! The interpolation uses the dimensionless depth law and the
dimensionless argument on one fixed plane. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace UV.SectorPlane

theorem Plane.interpolated_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (diamond : Plane E) {a M t : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (ht : t ∈ Icc (0:ℝ) 1) :
    let ρ := affineKernelMeasure (oqedMeasure (a*M)) t
    IsProbabilityMeasure ρ ∧ ρ {0} = ENNReal.ofReal (1-t) ∧
    (∀ q : LoopMomentum, laplace ρ (a^2 * diamond.lineSquare q) =
      (1-t) + t * kernel a M (‖q‖^2)) ∧
    (∀ β : ℝ, 0 < β → (extendedInverseMoment ρ β < ⊤ ↔ t = 1)) := by
  letI := oqedMeasure_probability (mul_nonneg ha.le hM)
  have hz := oqedMeasure_no_atom (a*M) 0
  have hn : ∀ᵐ τ ∂oqedMeasure (a*M), 0 ≤ τ := by
    rw [ae_iff]
    simp only [not_le]
    exact measure_mono_null Iio_subset_Iic_self (oqedMeasure_nonnegative_support _)
  refine ⟨affineKernelMeasure_probability _ ht, affineKernelMeasure_atom _ hz _, ?_, ?_⟩
  · intro q
    rw [affineKernelMeasure_laplace _ hn ht (by rw [Plane.lineSquare_norm]; positivity),
      affineKernelInterpolation, (diamond.oqed_scaling ha.le M q).2]
  · intro β hb
    rw [extendedInverseMoment_lt_top_iff, affineKernelMeasure_atom _ hz]
    constructor
    · intro h
      exact le_antisymm ht.2 (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.1))
    · rintro rfl
      simpa [affineKernelMeasure] using
        (oqedInverseMoment_finite (a*M) (r := β) (by linarith))

end UV.SectorPlane
