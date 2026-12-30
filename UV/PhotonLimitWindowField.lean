import UV.PhotonLimitWindowMode
import UV.PhotonLimitPairBulk

/-! One null set of spatial momenta suffices for all transverse real unit probes. Each limiting process retains the Maxwell bound, the lower mass interval and the original Laplace representation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonLimit.Cell.Family.Average

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.PhotonBand.Window UV.PhotonLimit.Spectral Real
open UV.PhotonLimit.Cell.Parameters
set_option synthInstance.maxHeartbeats 200000
variable {P : Parameters} {C q : ℝ} {G : Family P C q} (W : G.Average)

theorem soft_modes : ∀ᵐ u : Spatial ∂volume, u ≠ 0 ∧
    ∀ v : UnitVector Spatial, ⟪u,v.val⟫ = 0 →
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ, 0 < E) ∧
        (∀ t, 0 ≤ t → lap μ t = W.physical u v.val t) ∧
        floorMass (δ C q) ≤ (squared μ).real (window (ratio (δ C q)) (‖u‖^2)) ∧
        √(ratio (δ C q))*floorMass (δ C q)/(2*‖u‖) ≤ μ.real (interval (ratio (δ C q)) ‖u‖) ∧
        portion (δ C q)*μ.real univ ≤ μ.real (interval (ratio (δ C q)) ‖u‖) := by
  filter_upwards [W.full] with u h
  exact ⟨h.1,fun v e => mode_exists (W.mode h v e)⟩

theorem below_threshold {B : ℝ} {u : Spatial} (hu : W.GoodPoint u)
    (hb : ‖u‖ ≤ B * √(ratio (δ C q))) (v : UnitVector Spatial) (hv : ⟪u,v.val⟫ = 0)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : ∀ᵐ E ∂μ, 0 ≤ E) (he : ∀ t, 0 ≤ t → lap μ t = W.physical u v.val t) :
    √(ratio (δ C q))*floorMass (δ C q)/(2*‖u‖) ≤ μ.real (Ioo 0 B) := by
  have ha := Real.sqrt_pos.mpr (ratio_pos (P.δ_nn G.bound q) G.small)
  refine ((mode_weight (W.mode hu v hv) μ hs he).2.1).trans (measureReal_mono ?_)
  intro E hE
  exact ⟨(mul_nonneg ha.le (norm_nonneg _)).trans_lt hE.1,
    hE.2.trans_le ((div_le_iff₀ ha).mpr hb)⟩

theorem soft_ae (B : ℝ) : ∀ᵐ u : Spatial ∂volume, ‖u‖ < B * √(ratio (δ C q)) →
    ∀ v : UnitVector Spatial, ⟪u,v.val⟫ = 0 →
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → (∀ᵐ E ∂μ, 0 ≤ E) →
      (∀ t, 0 ≤ t → lap μ t = W.physical u v.val t) → 0 < μ (Ioo 0 B) := by
  filter_upwards [W.full] with u h b v e μ hμ p l
  have h0 := norm_pos_iff.mpr h.1
  have h1 := ratio_pos (P.δ_nn G.bound q) G.small
  have h2 := floor_pos (P.δ_nn G.bound q)
  have hl : 0 < μ.real (Ioo 0 B) := lt_of_lt_of_le (by positivity)
    (W.below_threshold h b.le v e μ p l)
  exact (ENNReal.toReal_pos_iff.mp hl).1

end UV.PhotonLimit.Cell.Family.Average
