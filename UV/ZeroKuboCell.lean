import UV.ZeroKuboTorus

/-! The normalized preparation uses the full physical volume. Unfolding and shifting this cell are exact measure identities. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace

variable (b : Frame)

theorem unfold_cell (f : V → ℝ≥0∞) (hf : Measurable f) (d : V) :
    (∫⁻ x, ∑' w : Net b,f ((w:V)+x+d) ∂cellVolume b)=∫⁻ z,f z := by
  rw [lintegral_tsum (f:=fun (w : Net b) (x : V) => f ((w:V)+x+d))
    (fun w => (hf.comp ((measurable_const.add measurable_id).add_const d)).aemeasurable)]
  letI : MeasurableVAdd (Net b) V :=
    inferInstanceAs (MeasurableVAdd (Net b).toAddSubgroup V)
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  exact ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum''
    (fun z => f (z+d))).symm.trans (lintegral_add_right_eq_self _ d)

theorem cell_ne : cellVolume b≠0 := by
  letI : VAddInvariantMeasure (Net b) V volume :=
    inferInstanceAs (VAddInvariantMeasure (Net b).toAddSubgroup V volume)
  intro h
  have he := congrArg (fun ν : Measure V => ν univ) h
  simp only [cellVolume,Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at he
  exact (ZSpan.isAddFundamentalDomain b volume).measure_ne_zero
    (NeZero.ne (volume : Measure V)) he

theorem cell_pos : 0 < (cellVolume b).real univ := by
  haveI : NeZero (cellVolume b) := ⟨cell_ne b⟩
  exact measureReal_univ_pos

theorem cell_hit (x : V) (w : Net b) :
    ((w:V)+x ∈ ZSpan.fundamentalDomain b) ↔ w= -ZSpan.floor b x :=
  ZSpan.vadd_mem_fundamentalDomain b w x

theorem select_image (x : V) : (((-ZSpan.floor b x : Net b) : V)+x)=ZSpan.fract b x := by
  rw [ZSpan.fract_apply,Submodule.coe_neg];abel

theorem fold_cell (f : V → ℝ≥0∞) (x : V) :
    (∑' w : Net b,(ZSpan.fundamentalDomain b).indicator f ((w:V)+x)) = f (ZSpan.fract b x) := by
  rw [tsum_eq_single (-ZSpan.floor b x)]
  · rw [select_image,indicator_of_mem (ZSpan.fract_mem_fundamentalDomain b x)]
  intro w hw
  exact indicator_of_notMem (mt (cell_hit b x w).mp hw) _

theorem fract_meas : Measurable (ZSpan.fract b) := by
  intro S hs
  change MeasurableSet S at hs
  have he : (ZSpan.fract b) ⁻¹' S =
      ⋃ w : Net b,(fun x => (w:V)+x) ⁻¹' (ZSpan.fundamentalDomain b ∩ S) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,cell_hit,exists_eq_left,select_image]
  rw [he]
  exact MeasurableSet.iUnion fun _ => ((ZSpan.fundamentalDomain_measurableSet b).inter hs).preimage
    (measurable_const.add measurable_id)

theorem roll (d : V) :
    MeasurePreserving (fun x => ZSpan.fract b (x+d)) (cellVolume b) (cellVolume b) := by
  have hm : Measurable (fun x : V => ZSpan.fract b (x+d)) := (fract_meas b).comp (measurable_id.add_const d)
  refine ⟨hm,?_⟩
  ext S hs
  let f := S.indicator (fun _ : V => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have hh := unfold_cell b ((ZSpan.fundamentalDomain b).indicator f)
    (hf.indicator (ZSpan.fundamentalDomain_measurableSet b)) d
  simp_rw [add_assoc,fold_cell] at hh
  rw [lintegral_indicator (ZSpan.fundamentalDomain_measurableSet b)] at hh
  change (∫⁻ x,f (ZSpan.fract b (x+d)) ∂cellVolume b)=∫⁻ x,f x ∂cellVolume b at hh
  rw [←lintegral_map hf hm] at hh
  simpa [f,lintegral_indicator hs] using hh

end UV.SlabPhoton.Periodic
