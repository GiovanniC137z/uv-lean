import UV.OpticalEndpointShiftStates

/-! A joint absolute integral including the countable incoming sectors and both endpoint preparations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace BundleGap
variable (B:BundleGap) (E:B.Sector ≃ B.Sector)
variable {Y:Type} [MeasurableSpace Y] {ν:Measure Y} [SFinite ν]

theorem direct_bound {A:B.Fibres Y} (h:B.BoundedFibres A ν) :
    ∃ D:ℝ,0≤D ∧ ∀ v w:B.Vector, Integrable (B.diagonal E A v w) (Measure.count.prod ν) ∧
      (∫ q,‖B.diagonal E A v w q‖ ∂Measure.count.prod ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨m,D,u,b⟩:=h
  refine ⟨D,u,fun v w=>?_⟩
  have g:Measurable (B.diagonal E A v w):=measurable_from_prod_countable_right
    (fun j=>m j (v j) (w (E j)))
  have f:=((B.shifted_sum E v w).1).const_mul D
  have e (j:B.Sector) : ‖∫ q,‖B.diagonal E A v w (j,q)‖ ∂ν‖≤D*(‖v j‖*‖w (E j)‖) := by
    rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
    exact (b j (v j) (w (E j))).2.trans_eq (by ring)
  have i : Integrable (B.diagonal E A v w) (Measure.count.prod ν) :=
    (integrable_prod_iff g.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun j=>(b j (v j) (w (E j))).1,f.mono' (measurable_of_countable _).aestronglyMeasurable
        (ae_of_all _ e)⟩
  refine ⟨i,?_⟩
  rw [integral_prod _ i.norm]
  refine (integral_mono i.norm.integral_prod_left f (fun j=>(le_abs_self _).trans (e j))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (B.shifted_sum E v w).2 u).trans_eq (by ring)

theorem trace_bound {A:B.Fibres Y} (h:B.BoundedFibres A ν) (d:B.Trace) :
    Integrable (B.prepared E A d) (Measure.count.prod (Measure.count.prod ν)) := by
  have m:Measurable (B.prepared E A d) := measurable_from_prod_countable_right fun i=>
    measurable_from_prod_countable_right fun j=>h.1 j (d.col i j) (d.col i (E j))
  obtain ⟨D,_,b⟩:=B.direct_bound E h
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun i=>(b (d.col i) (d.col i)).1,integrable_count_iff.mpr ?_⟩
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ (d.hs.mul_left D)
  intro i
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
  exact (b (d.col i) (d.col i)).2.trans_eq (by ring)


end BundleGap

end UV.OpticalMoment
