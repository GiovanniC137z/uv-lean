import UV.ZeroKuboTorus
import Mathlib.MeasureTheory.Integral.Prod

/-! A direct L² estimate for line sampling. The averaging law has total mass one and the second moment comparison is proved before exchanging the integrals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


def segmentLaw : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure segmentLaw := by
  constructor
  simp [segmentLaw,Real.volume_Ioc]

theorem segment_one : segmentLaw.real univ=1 := by simp [measureReal_def]

theorem bounded_int {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : AEStronglyMeasurable f μ) {B : ℝ} (h : ∀ y, |f y|≤B) :
    Integrable f μ :=
  (integrable_const B).mono' hf (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (h y))

theorem average_square {f : ℝ → ℝ} (hf : Integrable f segmentLaw)
    (hg : Integrable (fun t => f t^2) segmentLaw) :
    (∫ t,f t ∂segmentLaw)^2≤∫ t,f t^2 ∂segmentLaw := by
  let c := ∫ t,f t ∂segmentLaw
  have h := integral_mono ((hf.const_mul (2*c)).sub (integrable_const (c^2))) hg
    (show (fun t => 2*c*f t)-(fun _ => c^2) ≤ fun t => f t^2 from
      fun t => by simp only [Pi.sub_apply];nlinarith [sq_nonneg (c-f t)])
  simp only [Pi.sub_def,integral_sub (hf.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,segment_one,one_smul] at h
  change 2*c*c-c^2 ≤ _ at h
  exact le_trans (show c^2≤2*c*c-c^2 by linarith) h

theorem segment_bound {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (f : Y → ℝ → ℝ) (hm : Measurable (Function.uncurry f))
    {B C : ℝ} (hb : ∀ y t, |f y t|≤B)
    (hc : ∀ t ∈ Ioc (0:ℝ) 1,(∫ y,f y t^2 ∂μ)≤C) :
    Integrable (fun y => (∫ t,f y t ∂segmentLaw)^2) μ ∧
      (∫ y,(∫ t,f y t ∂segmentLaw)^2 ∂μ)≤C := by
  have h (y t) : |f y t^2|≤B^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y t) _
  have hi : Integrable (Function.uncurry (fun y t => f y t^2)) (μ.prod segmentLaw) :=
    bounded_int _ (hm.pow_const 2).aestronglyMeasurable (fun p => h p.1 p.2)
  have hj (y) : (∫ t,f y t ∂segmentLaw)^2 ≤ ∫ t,f y t^2 ∂segmentLaw := by
    have hx : Measurable (f y) := hm.comp (measurable_const.prodMk measurable_id)
    exact average_square (bounded_int _ hx.aestronglyMeasurable (hb y))
      (bounded_int _ (hx.pow_const 2).aestronglyMeasurable (h y))
  have hp : Integrable (fun y => (∫ t,f y t ∂segmentLaw)^2) μ :=
    hi.integral_prod_left.mono'
      (hm.stronglyMeasurable.integral_prod_right'.measurable.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hj y))
  refine ⟨hp,(integral_mono hp hi.integral_prod_left hj).trans ?_⟩
  change (∫ y, ∫ t,f y t^2 ∂segmentLaw ∂μ)≤C
  rw [integral_integral_swap hi]
  apply le_trans (integral_mono_ae hi.integral_prod_right (integrable_const C)
    ((ae_restrict_mem measurableSet_Ioc).mono hc))
  rw [integral_const,segment_one,one_smul]

end UV.SlabPhoton.Periodic
