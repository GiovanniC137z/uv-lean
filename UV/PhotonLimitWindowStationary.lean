import UV.PhotonLimitWindowRegion
import UV.PhotonLimitWindowDecay

/-! Consequences for the same stationarity construction. The bounds use the time kernel in the spatial Fourier representation of the limiting photon covariance. They allow no loss of directions or change of subsequence with duration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonLimit.Cell.Family.Average

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.PhotonBand.Window UV.PhotonLimit.Spectral Real
open UV.PhotonLimit.Cell.Parameters
set_option synthInstance.maxHeartbeats 200000
variable {P : Parameters} {C q : ℝ} {G : Family P C q} (W : G.Average)

def bounds : Prop :=
  ∀ᵐ u : Spatial ∂volume, u ≠ 0 ∧ ∀ v : UnitVector Spatial, ⟪u,v.val⟫ = 0 →
    (∀ τ : ℝ, 0 ≤ τ →
      exp (-(τ / √(ratio (δ C q)))) * (√(ratio (δ C q))*floorMass (δ C q)/2) ≤
        ‖u‖ * W.physical u v.val (τ/‖u‖) ∧
      ‖u‖ * W.physical u v.val (τ/‖u‖) ≤ 1/(2*(1-δ C q))) ∧
    (∀ B : ℝ, ‖u‖ < B * √(ratio (δ C q)) → ∀ A : ℝ,
      ∀ᶠ t : ℝ in atTop, A * exp (-B*t) < W.physical u v.val t)

theorem uniform_directions : W.bounds := by
  refine W.full.mono fun u h => ⟨h.1,fun v e => ?_⟩
  exact ⟨fun _ ht => scaled (W.mode h v e) ht,fun _ hb => slow (W.mode h v e) hb⟩

theorem no_rate :
    ¬ ∃ B : ℝ, 0 < B ∧ ∀ᵐ u : Spatial ∂volume, u ≠ 0 →
      ∃ v : UnitVector Spatial, ⟪u,v.val⟫ = 0 ∧
        ∃ A : ℝ, ∀ᶠ t : ℝ in atTop, W.physical u v.val t ≤ A * exp (-B*t) := by
  rintro ⟨B,hB,hg⟩
  have hr := mul_pos hB (sqrt_pos.mpr (ratio_pos (P.δ_nn G.bound q) G.small))
  have hz : ∀ᵐ u : Spatial ∂volume, u ∉ Metric.ball 0 (B * √(ratio (δ C q))) := by
    filter_upwards [hg,W.uniform_directions] with u he h hb
    obtain ⟨v,e,A,hA⟩ := he h.1
    have hd := (h.2 v e).2 B (by simpa [Metric.mem_ball] using hb) A
    obtain ⟨_,h1,h2⟩ := (hd.and hA).exists
    exact h1.not_ge h2
  exact (Metric.measure_ball_pos volume (0 : Spatial) hr).ne'
    (by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hz)

theorem stationary (P : Parameters) :
    ∃ C : ℝ, P.Budget C ∧ ∀ q : ℝ, δ C q < 1 →
      PairBulk P C q ∧ ∀ (G : Family P C q) (W : G.Average),
        W.bounds ∧ ∀ B r : ℝ, 0 < B → 0 < r →
          0 < volume {u : Spatial | ‖u‖ < r ∧ W.sees B u} := by
  obtain ⟨C,hC,h⟩ := closing_uv_pair_bulk P
  exact ⟨C,hC,fun q e => ⟨h q e,fun _ W => ⟨W.uniform_directions,
    fun _ _ hB hr => W.low_region hB hr⟩⟩⟩

end UV.PhotonLimit.Cell.Family.Average
