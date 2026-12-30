import UV.PhotonLimitWindowField
import UV.ZeroBoxUniformAxes

/-! Any prescribed low-frequency interval is seen in every polarization on a positive-volume set of nonzero momenta inside every ball about the origin. No simultaneous choice of representatives in momentum is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PhotonLimit.Cell.Family.Average

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.PhotonBand.Window UV.PhotonLimit.Spectral Real
open UV.PhotonLimit.Cell.Parameters
set_option synthInstance.maxHeartbeats 200000
variable {P : Parameters} {C q : ℝ} {G : Family P C q} (W : G.Average)

def sees (B : ℝ) (u : Spatial) : Prop :=
  u ≠ 0 ∧ (∃ v : UnitVector Spatial, ⟪u,v.val⟫ = 0) ∧
    ∀ v : UnitVector Spatial, ⟪u,v.val⟫ = 0 →
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ, 0 < E) ∧
        (∀ t, 0 ≤ t → lap μ t = W.physical u v.val t) ∧ 0 < μ (Ioo 0 B)

theorem low_region {B r : ℝ} (hB : 0 < B) (hr : 0 < r) :
    0 < volume {u : Spatial | ‖u‖ < r ∧ W.sees B u} := by
  let R := min r (B*√(ratio (δ C q)))
  have hR : 0 < R :=
    lt_min hr (mul_pos hB (sqrt_pos.mpr (ratio_pos (P.δ_nn G.bound q) G.small)))
  apply (Metric.measure_ball_pos volume (0 : Spatial) hR).trans_le
  apply measure_mono_ae
  filter_upwards [W.spectrum,W.soft_ae B] with u h v hball
  have h0 : ‖u‖ < R := by
    simpa only [dist_zero_right] using Metric.mem_ball.mp
      (show u ∈ Metric.ball 0 R from hball)
  obtain ⟨hr',hb⟩ := lt_min_iff.mp h0
  refine ⟨hr',h.1,UV.BoxLimit.Uniform.unit_perp u,fun p e => ?_⟩
  obtain ⟨μ,hμ,hp,hl,_⟩ := h.2 p e
  exact ⟨μ,hμ,hp,hl,v hb p e μ hμ (hp.mono fun _ a => a.le) hl⟩

/-- Even selecting a different transverse unit vector and a different
positive representation at each momentum cannot create a common gap. -/
theorem no_gap :
    ¬ ∃ B : ℝ, 0 < B ∧ ∀ᵐ u : Spatial ∂volume, u ≠ 0 →
      ∃ v : UnitVector Spatial, ⟪u,v.val⟫ = 0 ∧
        ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ, 0 ≤ E) ∧
          (∀ t, 0 ≤ t → lap μ t = W.physical u v.val t) ∧ μ (Ioo 0 B) = 0 := by
  rintro ⟨B,hB,hg⟩
  have hr := mul_pos hB (sqrt_pos.mpr (ratio_pos (P.δ_nn G.bound q) G.small))
  have hz : ∀ᵐ u : Spatial ∂volume, u ∉ Metric.ball 0 (B * √(ratio (δ C q))) := by
    filter_upwards [hg,W.soft_ae B,W.full] with u he h h0 hb
    obtain ⟨v,e,μ,hμ,p,l,hz⟩ := he h0.1
    exact (h (by simpa [Metric.mem_ball] using hb) v e μ hμ p l).ne' hz
  exact (Metric.measure_ball_pos volume (0 : Spatial) hr).ne'
    (by simpa only [not_not,setOf_mem_eq] using ae_iff.mp hz)

end UV.PhotonLimit.Cell.Family.Average
