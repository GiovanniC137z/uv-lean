import UV.ZeroBoxFTC
import UV.ZeroBoxWinding
import UV.ZeroBoxModes
import UV.ZeroBoxApprox

/-! Interpolation and chord fractions use a common probability space. Average over them without imposing a uniform pointwise majorant in the moving loop momentum. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 6000000

local notation "V" => OSFourSpace

variable {S L : Type*} [MeasurableSpace S] [DecidableEq L] [Fintype L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H : RootedHopping ι} {m : ℝ} (hm : 0<m)
local notation "Args" => S × (L → V)
variable (μ : Measure S) [IsProbabilityMeasure μ] {r : S → ℝ}
  (hr : Measurable r) (hI : ∀ s,|r s|≤1) {F : CTField (S × (L → OSFourSpace)) ℂ}

def total (F : CTField (S × (L → OSFourSpace)) ℂ) (q : L → V) := ∫ s,full F (s,q) ∂μ

def imageSum (F : CTField (S × (L → OSFourSpace)) ℂ) (d : ℝ) (q : L → V) :=
  ∫ s,boxIntegral d (F (s,q)) ∂μ

omit [DecidableEq L] [Fintype L] in
theorem total_meas (h : Measurable (full F)) : Measurable (total μ F) :=
  h.stronglyMeasurable.integral_prod_left'.measurable

omit [DecidableEq L] [Fintype L] in
theorem image_meas (h : Measurable (fun z : Args × RootMomentum => F z.1 z.2)) (d : ℝ) :
    Measurable (fun y => boxIntegral d (F y)) := by
  have hf : Measurable (fun z : Args × Spatial => freq (F z.1) (floorAt d z.2+0)) := by
    have he := h.comp (show Measurable (fun z : (Args × Spatial) × ℝ =>
        (z.1.1,z.2,floorAt d z.1.2+0)) from (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (((floor_meas d).comp
        (measurable_snd.comp measurable_fst)).add measurable_const)))
    exact he.stronglyMeasurable.integral_prod_right'.measurable
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

omit [DecidableEq L] [Fintype L] in
theorem uniform_joint (h : Measurable (fun z : Args × RootMomentum => F z.1 z.2))
    {C : ℝ} (hC : ∀ y,Integrable (F y) ∧ (∫ x,‖F y x‖)≤C) (q : L → V) :
    Integrable (fun z : S × RootMomentum => F (z.1,q) z.2) (μ.prod volume) := by
  have he := h.comp (show Measurable (fun z : S × RootMomentum => ((z.1,q),z.2)) from
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  apply (integrable_prod_iff he.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun s => (hC (s,q)).1,?_⟩
  apply (integrable_const C).mono' he.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards with s
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hC (s,q)).2

include hm hr hI

omit [DecidableEq L] [Fintype L] in
theorem average_winding (h : CTCombination (ctLoop H m (r ∘ Prod.fst)) F) :
    Corrects (imageSum μ F) (total μ F) ∧ ∀ d,Measurable (imageSum μ F d) := by
  obtain ⟨hu,C,hC⟩ := ct_loop_bounds hm (hr.comp measurable_fst) (fun x => hI x.1) h
  have hi := full_meas hm (hr.comp measurable_fst) (fun x => hI x.1) h
  have hb := image_meas hu
  refine ⟨⟨?_,?_⟩,fun d => (hb d).stronglyMeasurable.integral_prod_left'.measurable⟩
  · obtain ⟨A,hA,ha⟩ := full_bound hm (hr.comp measurable_fst) (fun x => hI x.1) h
    refine ⟨A,hA,fun q => ?_⟩
    simpa using norm_integral_le_of_norm_le_const (μ:=μ)
      (ae_of_all _ fun s => ha (s,q))
  intro n
  obtain ⟨A,hA,ha⟩ := winding H hm (fun x => hI x.1) h n
  refine ⟨A,hA,fun d hd hd' q => ?_⟩
  have ht : Integrable (fun s => full F (s,q)) μ :=
    (uniform_joint μ hu hC q).integral_prod_left
  have hdif : Integrable (fun s => boxIntegral d (F (s,q))-full F (s,q)) μ :=
    (integrable_const (A*d^n)).mono' (((hb d).sub hi).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun s => (ha d hd hd' (s,q)).2)
  have he : Integrable (fun s => boxIntegral d (F (s,q))) μ := by
    simpa only [Pi.add_def,sub_add_cancel] using hdif.add ht
  unfold imageSum total
  rw [←integral_sub he ht]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=μ) (ae_of_all _ fun s => (ha d hd hd' (s,q)).2)

end UV.BoxLimit