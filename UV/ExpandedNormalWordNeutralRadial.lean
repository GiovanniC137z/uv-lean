import UV.ExpandedNormalWordIntegralRadialMeasure
import UV.ExpandedNormalWordIntegralNeutral

/-! The exact scalar radial Green-word criterion in the all-neutral
sector, before any duration or angular summation is performed.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace UV.ExpandedNormalWord

theorem depthGreenWord_all_neutral {n : ℕ} (p : Fin (n + 1) → ℝ) :
    depthGreenWord p (fun _ => 0) =
      neutralDepthKernel (fun i => 1 + (p i - 8) / 3) id (fun i => i + 1) := by
  funext z
  simp [depthGreenWord, neutralDepthKernel, depthVertexWeight,
    UV.RoughCurvature.collarModeGreen]

/-- Full necessary and sufficient test for the original radial Green
integral in a neutral cyclic sector. The equality and divergence cases
are included, and every zero-mode edge is retained. -/
theorem radialGreenWord_all_neutral_finite_iff {n : ℕ}
    (p : Fin (n + 1) → ℝ) :
    (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
      ENNReal.ofReal (radialGreenWord p (fun _ => 0) r)) ≠ ⊤ ↔
      ∀ S : Finset (Fin (n + 1)), S.Nonempty →
        (∑ i ∈ S, (1 + (p i - 8) / 3)) +
          ((Finset.univ.filter fun i => i ∈ S ∧ i + 1 ∈ S).card : ℝ) < 0 := by
  rw [radialGreenWord_lintegral_eq_depthGreenWord, depthGreenWord_all_neutral]
  simpa only [positiveBlockDomain, subsetCost_eq_sum_add_internal_edge_count, id_eq] using
    (neutralDepthKernel_lintegral_ne_top_iff
      (fun i : Fin (n + 1) => 1 + (p i - 8) / 3) id (fun i => i + 1))

end UV.ExpandedNormalWord
