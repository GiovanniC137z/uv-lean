import UV.ZeroShellMotion

/-! Lorentz-invariant shell measure from a fixed radial band of four-dimensional volume. The radial coordinate is pushed out entirely, leaving one copy of the unit-velocity space. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open Real
open scoped Classical

def band := {x : W | 0<x.1 ∧ 1<form x x ∧ form x x<4}

theorem band_open : IsOpen band := by
  have hc : Continuous (fun x => form x x) := form_cont.comp (continuous_id.prodMk continuous_id)
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))

theorem band_future {x : W} (h : x∈band) : Future x := ⟨h.1,zero_lt_one.trans h.2.1⟩

def toUnit (x : W) := if Future x then (√(form x x))⁻¹ • x else rest.val

theorem form_scale (a b : ℝ) (x y : W) :
    form (a • x) (b • y) = a*b*form x y := by
  simp only [form,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
  ring

theorem unit_in (x : W) : toUnit x ∈ shell := by
  by_cases h : Future x
  · rw [toUnit,if_pos h]
    refine ⟨mul_pos (inv_pos.mpr (sqrt_pos.mpr h.2)) h.1,?_⟩
    rw [form_scale,←sq,inv_pow,sq_sqrt h.2.le,inv_mul_cancel₀ h.2.ne']
  · rw [toUnit,if_neg h]; exact rest.property

def velocity (x : W) : Vel := ⟨toUnit x,unit_in x⟩

theorem velocity_measurable : Measurable velocity := by
  have hc : Continuous (fun x => form x x) := form_cont.comp (continuous_id.prodMk continuous_id)
  have hm : MeasurableSet {x | Future x} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const hc)).measurableSet
  exact (Measurable.ite hm (hc.measurable.sqrt.inv.smul measurable_id)
    measurable_const).subtype_mk

def shellMeasure : Measure Vel := (volume.restrict band).map velocity

theorem shell_nonzero : 0 < shellMeasure univ := by
  rw [shellMeasure,Measure.map_apply velocity_measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  apply band_open.measure_pos volume
  exact ⟨(3/2,0),by norm_num [band,form]⟩

instance shell_finite : IsFiniteMeasureOnCompacts shellMeasure := by
  constructor
  intro K hK
  rw [shellMeasure,Measure.map_apply velocity_measurable hK.measurableSet,
    Measure.restrict_apply (velocity_measurable hK.measurableSet)]
  let F := fun p : ℝ × Vel => p.1 • p.2.val
  have hc : IsCompact (F '' (Icc 1 2 ×ˢ K)) :=
    (isCompact_Icc.prod hK).image (by unfold F; fun_prop)
  apply lt_of_le_of_lt (measure_mono ?_) (hc.measure_lt_top (μ:=volume))
  intro x hx
  have h : x∈band := hx.2
  have hp := (band_future h).2
  have hv : √(form x x) ∈ Icc (1:ℝ) 2 :=
    ⟨(le_sqrt (by norm_num) hp.le).mpr (by simpa using h.2.1.le),
     (sqrt_le_iff.mpr ⟨by norm_num,by norm_num;exact h.2.2.le⟩)⟩
  refine ⟨(√(form x x),velocity x),⟨hv,hx.1⟩,?_⟩
  change √(form x x) • toUnit x = x
  rw [toUnit,if_pos (band_future h),smul_inv_smul₀ (sqrt_pos.mpr hp).ne']

theorem Lorentz.band_iff (A : Lorentz) (x : W) : A.L x∈band ↔ x∈band := by
  constructor
  · intro h
    have hf := (A.time _).mp (band_future h)
    exact ⟨hf.1,by rw [←A.pair x x];exact h.2⟩
  · intro h
    have hf := (A.time _).mpr (band_future h)
    exact ⟨hf.1,by rw [A.pair];exact h.2⟩

theorem Lorentz.velocity_map (A : Lorentz) {x : W} (h : x∈band) :
    velocity (A.L x) = A.act (velocity x) := by
  apply Subtype.ext
  change toUnit _ = A.L (toUnit _)
  rw [toUnit,toUnit,if_pos (band_future h),if_pos ((A.time _).mpr (band_future h)),
    A.pair,map_smul]

theorem Lorentz.invariant (A : Lorentz) :
    MeasurePreserving A.act shellMeasure shellMeasure := by
  refine ⟨A.act_cont.measurable,?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply A.act_cont.measurable hs,shellMeasure,
    Measure.map_apply velocity_measurable (A.act_cont.measurable hs),
    Measure.map_apply velocity_measurable hs,
    Measure.restrict_apply (velocity_measurable (A.act_cont.measurable hs)),
    Measure.restrict_apply (velocity_measurable hs)]
  rw [←A.haar.measure_preimage (s:=velocity ⁻¹' s ∩ band)
    ((velocity_measurable hs).inter band_open.measurableSet).nullMeasurableSet]
  congr 1
  ext x
  change A.act (velocity x)∈s ∧ x∈band ↔ velocity (A.L x)∈s ∧ A.L x∈band
  rw [A.band_iff]
  exact and_congr_left fun h => by rw [A.velocity_map h]

end UV.MassShell