import UV.ZeroBoxUniformCompact

/-! A spatial reciprocal grid tending to a family of nonexceptional transfers. The standard cells have a common error of at most four mesh widths. Geometric-time momentum is unchanged. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.BoxLimit.Uniform

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.CommonSink UV.SectorPlane.CTPacketGraph
local notation "V" => OSFourSpace

variable {E : Type} {n : ℕ} (G : CTPacketGraph E n)

structure Sides where
  R : ℕ → ℝ
  side : ∀ i, 1 ≤ R i
  large : Tendsto R atTop atTop

namespace Sides
variable (s : Sides)

def step (i : ℕ) := reciprocal (s.R i)
theorem positive (i) : 0 < s.step i := (reciprocal_positive (s.side i)).1
theorem small (i) : s.step i ≤ 1 := (reciprocal_positive (s.side i)).2
theorem shrink : Tendsto s.step atTop (𝓝 0) := reciprocal_limit s.large

def snap (i : ℕ) (q : Fin n → V) := sample (s.step i) ∘ q

theorem time (i : ℕ) (q : Fin n → V) (j : Fin n) :
    s.snap i q j 0 = q j 0 := sample_time _ _

theorem drift (i : ℕ) (q : Fin n → V) :
    ‖s.snap i q - q‖ ≤ 4 * s.step i := sample_norm q (s.positive i)

theorem follow {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {q : ℕ → Fin n → V} {t : Fin n → V} (ht : Tendsto q atTop (𝓝 t)) :
    Tendsto (fun l => s.snap (i l) (q l)) atTop (𝓝 t) := by
  have hd : Tendsto (fun l => s.snap (i l) (q l) - q l) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => s.drift _ _)
      (by simpa using (s.shrink.comp hi).const_mul 4)
  simpa only [sub_add_cancel,zero_add] using hd.add ht

theorem sample_zero (d : ℝ) : sample d 0 = 0 := by
  apply orderedPhotonChart.injective
  rw [sample,MeasurableEquiv.apply_symm_apply,Prod.ext_iff]
  constructor
  · exact (ordered_photon_chart_time (p:=0)).symm
  change node d (index d (point 0)) = point 0
  have h : point 0 = 0 := map_zero spaceProjection
  ext i
  simp [h,node,index]

theorem track {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {q : ℕ → Fin n → V} {t : Fin n → V} (ht : Tendsto q atTop (𝓝 t))
    (hu : ∀ l j,j ∉ G.marked → q l j = 0) (hn : G.Nonexceptional t) :
    MeshData G (s.step ∘ i) (fun l => s.snap (i l) (q l)) t where
  positive _ := s.positive _
  small _ := s.small _
  zero := s.shrink.comp hi
  limit := s.follow hi ht
  grid _ _ := grid_sample _ _
  unmarked l j hj := by rw [snap,Function.comp_apply,hu l j hj,sample_zero]
  regular := hn

end Sides

end UV.BoxLimit.Uniform
