import UV.HeatLinkCoverPeriod

/-! Unfolding for arbitrary integrable four-spin functions. Absolute summability is proved before interchanging the lattice images and the spin integral. -/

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

theorem cells (b : Frame) : (volume : Measure V) =
    Measure.sum (fun w : Net b => (cellVolume b).map (fun z : V => (w:V)+z)) := by
  letI : MeasurableVAdd (Net b) V :=
    inferInstanceAs (MeasurableVAdd (Net b).toAddSubgroup V)
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  ext S hs
  rw [Measure.sum_apply _ hs]
  let f := S.indicator fun _ : V => (1:ℝ≥0∞)
  have h := (ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' f
  rw [←lintegral_indicator_one hs]
  apply h.trans
  apply tsum_congr
  intro w
  rw [←lintegral_indicator_one hs,lintegral_map (f:=S.indicator (1:V → ℝ≥0∞))
    (g:=fun z : V => (w:V)+z) (measurable_const.indicator hs)
    (measurable_const.add measurable_id)]
  rfl

theorem spin_cells (b : Frame) : μ₀ =
    Measure.sum (fun w : Net b => (spinVolume b).map (slide w)) := by
  rw [cells b,Measure.prod_sum_left]
  congr 1
  funext w
  simpa only [Measure.map_id] using (Measure.map_prod_map (cellVolume b)
    (Measure.count : Measure (Fin 4)) (measurable_const (a:=(w:V)) |>.add measurable_id)
    measurable_id)

theorem unfold_spin (b : Frame) {f : SpinPoint → ℂ} (hf : Measurable f)
    (hi : Integrable f μ₀) :
    (∫ y, ∑' w : Net b,f (slide w y) ∂spinVolume b) = ∫ y,f y ∂μ₀ := by
  rw [spin_cells b] at hi ⊢
  rw [integral_sum_measure hi]
  have F : (∑' w : Net b,∫⁻ y,‖f (slide w y)‖ₑ ∂spinVolume b) ≠ ⊤ := by
    have q := hi.2.ne
    rw [lintegral_sum_measure] at q
    simp_rw [lintegral_map (f:=fun z => ‖f z‖ₑ) hf.enorm (slide _).measurable] at q
    exact q
  rw [integral_tsum (f:=fun (w : Net b) y => f (slide w y)) (fun w : Net b =>
    (hf.comp (slide w).measurable).aestronglyMeasurable) F]
  exact tsum_congr fun w =>
    (integral_map (slide w).measurable.aemeasurable hf.aestronglyMeasurable).symm

end UV.SlabPhoton.Cover
