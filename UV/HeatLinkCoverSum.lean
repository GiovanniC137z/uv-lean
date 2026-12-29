import UV.HeatLinkCoverPeriod

/-! The image sum converges absolutely, with a uniform bound at all pairs of points and all permitted volumes. -/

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

def image (b : Frame) (x y : SpinPoint) : ℂ := ∑' w : Net b,G.val x (slide w y)

theorem image_def (b : Frame) (x y : SpinPoint) :
    G.image b x y = ∑' w : Net b,G.val x (slide w y) := rfl

include hb

theorem packed_image (x y : SpinPoint) :
    Summable (fun w : Net b => ‖G.val x (slide w y)‖) ∧
    (∑' w : Net b,‖G.val x (slide w y)‖) ≤ C * ceiling s := by
  have t (w : Net b) : ‖G.val x (slide w y)‖ ≤ C*fade s ((w:V)+(y.1-x.1)) := by
    rw [← add_sub_assoc]; exact G.cost _ _
  obtain ⟨hi,h⟩ := packed hb G.pos (y.1-x.1)
  have j := (hi.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) t
  refine ⟨j,(j.tsum_le_tsum t (hi.mul_left C)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h G.nn

theorem has_image (x y : SpinPoint) :
    HasSum (fun w : Net b => G.val x (slide w y)) (G.image b x y) :=
  ((G.packed_image hb x y).1.of_norm).hasSum

theorem image_bound (x y : SpinPoint) : ‖G.image b x y‖ ≤ C * ceiling s :=
  (norm_tsum_le_tsum_norm (G.packed_image hb x y).1).trans (G.packed_image hb x y).2

theorem image_measurable : Measurable (Function.uncurry (G.image b)) := by
  let f := fun (w : Net b) (p : SpinPoint × SpinPoint) => G.val p.1 (slide w p.2)
  have h (w : Net b) : Measurable (f w) := G.measurable.comp
    (measurable_fst.prodMk ((slide w).measurable.comp measurable_snd))
  exact measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Net b)))
    (fun S => Finset.measurable_sum S fun w _ => h w)
    (tendsto_pi_nhds.mpr fun z => G.has_image hb z.1 z.2)

def cell (hb : Spaced b) : SlabKernel.Bounded SpinPoint where
  val := G.image b
  measurable := G.image_measurable hb
  bound := C*ceiling s
  nonneg := mul_nonneg G.nn (ceiling_nonneg _)
  bounded := G.image_bound hb

omit hb in
theorem first (h : Preserved b G.val) (u : Net b) (x y : SpinPoint) :
    G.image b (slide u x) y = G.image b x y := by
  unfold image
  rw [←(Equiv.addLeft u).tsum_eq (fun w : Net b => G.val (slide u x) (slide w y))]
  apply tsum_congr
  intro w
  change G.val (slide u x) (slide ((↑(u+w) : V)) y) = G.val x (slide w y)
  rw [Submodule.coe_add,←slide_add,h u]

end Radial

end UV.SlabPhoton.Cover
