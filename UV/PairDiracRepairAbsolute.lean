import UV.PairDiracRepairWaves

/-! Absolute bounds compose across dependent amplitudes on independent integration spaces. The mass on a fibre is estimated before the outer integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {B C : ℝ}

def Absolute (μ : Measure X) (f : X → ℂ) (B : ℝ) :=
  Integrable f μ ∧ (∫ x,‖f x‖ ∂μ) ≤ B

theorem Absolute.nonneg {f : X → ℂ} (h : Absolute μ f B) : 0≤B :=
  (integral_nonneg fun _ => norm_nonneg _).trans h.2

theorem Absolute.weaken {f : X → ℂ} (h : Absolute μ f B) (he : B≤C) : Absolute μ f C :=
  ⟨h.1,h.2.trans he⟩

theorem Absolute.scale {f : X → ℂ} (h : Absolute μ f B) (c : ℂ) :
    Absolute μ (fun x => c*f x) (‖c‖*B) := by
  refine ⟨h.1.const_mul _,?_⟩
  simp only [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

theorem Absolute.times [SFinite μ] [SFinite ν] {f : X → ℂ} {g : Y → ℂ}
    (h : Absolute μ f B) (k : Absolute ν g C) :
    Absolute (μ.prod ν) (fun z => f z.1*g z.2) (B*C) := by
  refine ⟨h.1.mul_prod k.1,?_⟩
  simp only [norm_mul]
  rw [integral_prod_mul (fun x => ‖f x‖) (fun y => ‖g y‖)]
  exact mul_le_mul h.2 k.2 (integral_nonneg fun _ => norm_nonneg _) h.nonneg

theorem Absolute.plus {f g : X → ℂ} (h : Absolute μ f B) (k : Absolute μ g C) :
    Absolute μ (fun x => f x+g x) (B+C) := by
  refine ⟨h.1.add k.1,?_⟩
  have hu := integral_mono (h.1.add k.1).norm (h.1.norm.add k.1.norm)
    (fun x => norm_add_le (f x) (g x))
  simp only [Pi.add_apply] at hu
  rw [integral_add h.1.norm k.1.norm] at hu
  exact hu.trans (add_le_add h.2 k.2)

theorem absolute_joint [SFinite μ] [SFinite ν] {f : X × Y → ℂ}
    (hf : Measurable f) {g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ x,Absolute ν (fun y => f (x,y)) (g x)) :
    Absolute (μ.prod ν) f (∫ x,g x ∂μ) := by
  let u (x : X) := ∫ y, ‖f (x,y)‖ ∂ν
  have hu : Integrable u μ := by
    refine hg.mono' hf.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0≤u x from integral_nonneg fun _ => norm_nonneg _)]
    exact (h x).2
  have hi := (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x => (h x).1,hu⟩
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  exact integral_mono hu hg (fun x => (h x).2)

theorem absolute_lattice [Countable X] [MeasurableSingletonClass X] [SFinite ν]
    {f : X × Y → ℂ} (hf : Measurable f) {g : X → ℝ} (hg : Summable g)
    (h : ∀ x,Absolute ν (fun y => f (x,y)) (g x)) :
    Absolute (Measure.count.prod ν) f (∑' x,g x) := by
  have hi : Integrable g Measure.count := integrable_count_iff.mpr hg.norm
  have hr := absolute_joint hf hi h
  simpa only [integral_countable' hi,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,
    one_smul] using hr

end UV.FixedShell
