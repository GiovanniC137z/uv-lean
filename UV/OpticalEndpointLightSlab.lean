import UV.OpticalEndpointLightDiagonalCost

/-! Fourth inverse moment bound for the trace of the actual positive relative perturbation on the whole three-dimensional reciprocal lattice. The time measure may be volume restricted to any finite slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Slab
open UV.SlabPhoton.Vacuum UV.RadialPhoton
variable {I:Type} [DecidableEq I] {μ:Measure ℝ} (R:Depth μ) (L:Torus I)
variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [IsFiniteMeasure μ]
variable (h:Integrable (fun t=>(R.r t)⁻¹^4) μ)

theorem trace {J:Type} {b:J→White I} (o:Orthonormal ℝ b):
    let A:=(interaction R L h).relative
    (∀ x:White I,0 ≤ inner ℝ (A x) x) ∧
    Summable (fun j=>inner ℝ (A (b j)) (b j)) ∧
    ∑' j,inner ℝ (A (b j)) (b j)≤2*L.C 1 R.R*∫ t,1+(R.r t)⁻¹^4 ∂μ:=by
  intro A
  obtain ⟨a,m⟩:=(interaction R L h).trace_class o
  refine ⟨(interaction R L h).nonnegative,a,m.trans ?_⟩
  have q:=diag_sum R L h
  rw [←ofReal_integral_eq_lintegral_ofReal (diag_int R L h)
    (.of_forall fun _=>sq_nonneg _)] at q
  have g:=ENNReal.ofReal_le_ofReal_iff (integral_nonneg (bound_nn R L)) |>.mp q
  apply g.trans
  rw [←integral_const_mul]
  refine integral_mono (show Integrable (bound R L) μ from h.const_mul _)
    (((integrable_const (1:ℝ)).add h).const_mul _) (fun t=>?_ )
  have d:=L.gap
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by unfold Torus.C;positivity)

end Slab

end UV.RadialLight
