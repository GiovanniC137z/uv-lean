import UV.ContinueTwoBandFourierVertexProduct
import UV.ContinueTwoBandFourierCycleSource

/-! The physical finite-volume trace coefficients as single integrals over
cyclically ordered position and carrier-time vertices. -/

noncomputable section
open MeasureTheory

namespace UV.SectorPlane

theorem twoBand_slab_closed_polygon (T : ℝ)
    {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
    {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) {m : ℝ} (hm : 0 ≤ m) (q g : ℝ)
    {σ L₁ L₂ L₃ : ℝ} (hσ : 0 < σ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (h₃ : 0 < L₃) (n : ℕ) :
    twoBandSlabClosedCycle T hA hφ hm q g hσ h₁ h₂ h₃ n =
      ∫ v : Fin (2*n+2) → TwoBandPoint, ∏ j : Fin (2*n+2),
        twoBandSlabHopKernel (if j.val%2 = 0 then false else true) A φ m q g σ L₁ L₂ L₃
          (v j) (v (finRotate _ j)) ∂(Measure.pi (fun _ => twoBandSlabMeasure T L₁ L₂ L₃)) := by
  unfold twoBandSlabClosedCycle
  rw [SlabKernel.closed_cycle_vertex_integral]
  apply integral_congr_ae
  apply ae_of_all; intro v
  apply Finset.prod_congr rfl; intro j _
  unfold SlabKernel.cycleSlot
  split_ifs <;> rfl

end UV.SectorPlane
