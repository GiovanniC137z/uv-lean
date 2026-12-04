import UV.DetectedMarkCost
import UV.ContinueOrderedEnvelopeChart

/-! Intrinsic meaning of the split (u,v). The detected component is taken
along a unit basis vector in the Euclidean carrier. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace UV.DetectedMark
open SectorPlane

private theorem chart_norm (k : OSFourSpace) :
    (orderedPhotonChart k).1 ^ 2 + ‖(orderedPhotonChart k).2‖ ^ 2 = ‖k‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq k, Fin.sum_univ_succ,
    EuclideanSpace.norm_sq_eq (orderedPhotonChart k).2]
  simp only [ordered_photon_chart_time, ordered_photon_chart_space, Real.norm_eq_abs, sq_abs]

/-- The full integral in any orthonormal frame agrees with the split-coordinate
cost. The detected component is the inner product with the actual unit axis. -/
theorem orthonormal_frame_cost (B : OrthonormalBasis (Fin 4) ℝ OSFourSpace)
    (m : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    let f := fun k : OSFourSpace =>
      weight m τ ⟪B 0, k⟫_ℝ / (1 + ‖k‖ ^ 2) ^ 2
    ‖B 0‖ = 1 ∧ Integrable f ∧ (∫ k, f k) = cost m τ := by
  let e := B.repr.toHomeomorph.toMeasurableEquiv.trans orderedPhotonChart
  have hp : MeasurePreserving e volume volume :=
    ordered_photon_chart_preserving.comp B.measurePreserving_repr
  have he (k : OSFourSpace) : envelope m τ (e k) =
      weight m τ ⟪B 0, k⟫_ℝ / (1 + ‖k‖ ^ 2) ^ 2 := by
    change weight m τ (orderedPhotonChart (B.repr k)).1 /
      (1 + (orderedPhotonChart (B.repr k)).1 ^ 2 + ‖(orderedPhotonChart (B.repr k)).2‖ ^ 2) ^ 2 = _
    rw [add_assoc, chart_norm, LinearIsometryEquiv.norm_map, ordered_photon_chart_time,
      B.repr_apply_apply]
  refine ⟨B.norm_eq_one 0, ?_, ?_⟩
  · exact (hp.integrable_comp_of_integrable (envelope_integrable m hτ)).congr
      (Filter.Eventually.of_forall he)
  · simpa only [he, cost] using hp.integral_comp e.measurableEmbedding (envelope m τ)

/-- When the detected direction is the carrier coordinate, reversing the
sector chart preserves the absolute mark and the denominator at the same offset. -/
theorem carrier_envelope_oriented {V : Type*} [Norm V] (diamond : Plane V)
    (m : ℕ) (τ : ℝ) (k : OSFourSpace) :
    envelope m τ (orderedPhotonChart (diamond.osOrientedChart k)) =
      envelope m τ (orderedPhotonChart k) := by
  have hspace : (orderedPhotonChart (osTimeReflect k)).2 = (orderedPhotonChart k).2 := by
    ext j
    simp [osTimeReflect, Fin.succ_ne_zero]
  cases diamond with
  | mk s b G =>
    cases s
    · rfl
    · change envelope m τ (orderedPhotonChart (osTimeReflect k)) = _
      unfold envelope
      rw [hspace]
      simp [weight, osTimeReflect]

end UV.DetectedMark
