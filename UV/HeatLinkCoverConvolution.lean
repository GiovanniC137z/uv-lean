import UV.HeatLinkCoverSum
import UV.HeatLinkCoverUnfold

/-! Absolute interchange for a cover convolution followed by summation in the second endpoint. Simultaneous periodicity lets the integration variable unfold exactly once. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Cover

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ComplexInnerProductSpace
open Periodic
local notation "μ₀" => (volume.prod (Measure.count : Measure (Fin 4)) : Measure SpinPoint)
local notation "H₀" => Lp ℂ 2 μ₀
variable {b : Frame} {a m v η : ℝ} {A : V → V}
namespace Radial
variable {C s : ℝ} (G : Radial C s) (hb : Spaced b)

variable {D t : ℝ} (H : Radial D t) (x y : SpinPoint)

theorem measurable_row : Measurable (G.val x) :=
  G.measurable.comp (measurable_const.prodMk measurable_id)

theorem measurable_col : Measurable (fun z => G.val z y) :=
  G.measurable.comp (measurable_id.prodMk measurable_const)

include hb

theorem image_col : Measurable (fun z => G.image b z y) :=
  (G.image_measurable hb).comp (measurable_id.prodMk measurable_const)

theorem integrable_image :
    Integrable (fun z => G.val x z * H.image b z y) μ₀ := by
  apply ((G.row x).1.mul_const (D * ceiling t)).mono'
    ((G.measurable_row x).mul (H.image_col hb y)).aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (H.image_bound hb z y) (norm_nonneg _)

theorem interchange :
    HasSum (fun w : Net b =>
      ∫ z,G.val x z * H.val z (slide w y) ∂μ₀)
      (∫ z,G.val x z * H.image b z y ∂μ₀) := by
  let f := fun (w : Net b) z => G.val x z * H.val z (slide w y)
  have r (w : Net b) : Measurable (f w) :=
    (G.measurable_row x).mul (H.measurable_col _)
  have S (z) : Summable fun w => ‖f w z‖ := by
    simp only [f,norm_mul]
    exact (H.packed_image hb z y).1.mul_left _
  apply hasSum_integral_of_dominated_convergence (F:=f)
    (fun w z => ‖f w z‖) (fun w => (r w).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => le_rfl) (ae_of_all _ S)
  · have u : Measurable (fun z => ∑' w,‖f w z‖) :=
      measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Net b)))
        (fun T => Finset.measurable_sum T fun w _ => (r w).norm)
        (tendsto_pi_nhds.mpr fun z => (S z).hasSum)
    apply ((G.row x).1.mul_const (D*ceiling t)).mono' u.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    simp only [f,norm_mul,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (H.packed_image hb z y).2 (norm_nonneg _)
  exact ae_of_all _ fun z => (H.has_image hb z y).mul_left _

theorem fold_action (a : Preserved b H.val) :
    (∫ z,G.image b x z * H.image b z y ∂spinVolume b) =
      ∫ z,G.val x z * H.image b z y ∂μ₀ := by
  rw [←unfold_spin b ((G.measurable_row x).mul (H.image_col hb y))
    (G.integrable_image hb H x y)]
  simp only [H.first a,image_def G,tsum_mul_right]

theorem convolution (a : Preserved b H.val) :
    HasSum (fun w : Net b => ∫ z,G.val x z * H.val z (slide w y) ∂μ₀)
      (∫ z,G.image b x z * H.image b z y ∂spinVolume b) := by
  rw [G.fold_action hb H x y a]
  exact G.interchange hb H x y

end Radial

end UV.SlabPhoton.Cover
