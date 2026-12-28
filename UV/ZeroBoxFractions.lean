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

theorem average_correction {X : Type*} [MeasurableSpace X]
    {f : S × X → ℂ} {B : ℝ → S × X → ℂ} (hi : Measurable f) (hb : ∀ d,Measurable (B d))
    (h : Corrects B f) :
    Corrects (fun d x => ∫ s,B d (s,x) ∂μ) (fun x => ∫ s,f (s,x) ∂μ) ∧
      ∀ d,Measurable (fun x => ∫ s,B d (s,x) ∂μ) := by
  have integ {g : S × X → ℂ} (hg : Measurable g) {A : ℝ} (ha : ∀ y,‖g y‖≤A) (x : X) :
      Integrable (fun s => g (s,x)) μ :=
    (integrable_const A).mono' (hg.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s => ha (s,x))
  obtain ⟨A,hA,ha⟩ := h.1
  obtain ⟨_,_,hc⟩ := h.bound
  refine ⟨⟨⟨A,hA,fun x => ?_⟩,?_⟩,fun d => (hb d).stronglyMeasurable.integral_prod_left'.measurable⟩
  · simpa using norm_integral_le_of_norm_le_const (μ:=μ)
      (f:=fun s => f (s,x)) (ae_of_all _ fun s => ha (s,x))
  intro n
  obtain ⟨D,hD,hd⟩ := h.2 n
  refine ⟨D,hD,fun d hp hu x => ?_⟩
  rw [←integral_sub (integ (hb d) (hc d hp hu) x) (integ hi ha x)]
  simpa using norm_integral_le_of_norm_le_const
    (μ:=μ) (f:=fun s => B d (s,x)-f (s,x)) (ae_of_all _ fun s => hd d hp hu (s,x))

theorem combined_loop {Q : Type*} [MeasurableSpace Q] {z : Q → ℝ} {f : CTField Q ℂ}
    (hp : 0<m) (hz : Measurable z) (hi : ∀ x,|z x|≤1)
    (h : CTCombination (ctLoop H m z) f) :
    Measurable (full f) ∧ Measurable (fun x : Q × RootMomentum => f x.1 x.2) ∧
    Corrects (fun d x => boxIntegral d (f x)) (full f) := by
  refine ⟨full_meas hp hz hi h,(ct_loop_bounds hp hz hi h).1,full_bound hp hz hi h,fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := winding H hp hi h n
  exact ⟨A,hA,fun d hd hd' x => (ha d hd hd' x).2⟩

include hm hr hI

omit [DecidableEq L] [Fintype L] in
theorem average_winding (h : CTCombination (ctLoop H m (r ∘ Prod.fst)) F) :
    Corrects (imageSum μ F) (total μ F) ∧ ∀ d,Measurable (imageSum μ F d) := by
  have hx := combined_loop (Q:=Args) (H:=H) (z:=r ∘ Prod.fst) (f:=F)
    hm (hr.comp measurable_fst) (fun x => hI x.1) h
  exact average_correction μ (X:=L → V) (f:=full F)
    (B:=fun d x => boxIntegral d (F x)) hx.1 (image_meas (F:=F) hx.2.1) hx.2.2

end UV.BoxLimit