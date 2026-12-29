import UV.OpticalEndpointLightGreen
import UV.OpticalEndpointLightRelative

/-! No momentum restriction on the time-dependent slab. Tonelli and the spatial trace give the fourth inverse-power estimate, also when the depth is arbitrarily close to zero. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Slab
open UV.SlabPhoton.Vacuum UV.RadialPhoton
variable {I:Type} [DecidableEq I] {μ:Measure ℝ} (R:Depth μ) (L:Torus I)
variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [IsFiniteMeasure μ]

abbrev slab (I:Type) [MeasurableSpace I] (μ:Measure ℝ):Measure (I × ℝ):=Measure.count.prod μ

def bound (t:ℝ):=2*L.C 1 R.R*(R.r t)⁻¹^4
omit [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [IsFiniteMeasure μ] in
theorem bound_nn (t:ℝ):0≤bound R L t:=by
  have a:=L.gap
  unfold bound Torus.C;positivity

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [IsFiniteMeasure μ] in
theorem diag_ae:∀ᵐ t ∂μ,(∑' i,ENNReal.ofReal (‖K R L (i,t)‖^2))≤ENNReal.ofReal (bound R L t):=by
  filter_upwards [R.hit] with t p
  have q:=L.budget 1 p.1 p.2
  have m:Summable fun i=>‖K R L (i,t)‖^2:=by
    simp_rw [exact_cost]
    exact q.1.mul_left 2
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) m]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [exact_cost]
  rw [tsum_mul_left,bound,mul_assoc]
  exact mul_le_mul_of_nonneg_left q.2 (by norm_num)

variable (h:Integrable (fun t=>(R.r t)⁻¹^4) μ)
include h
theorem diag_sum:
    (∫⁻ z,ENNReal.ofReal (‖K R L z‖^2) ∂slab I μ)≤ENNReal.ofReal (∫ t,bound R L t ∂μ):=by
  rw [slab,lintegral_prod_symm _ (norm_m R L).ennreal_ofReal.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal (show Integrable (bound R L) μ from h.const_mul _) (.of_forall (bound_nn R L))]
  simp_rw [lintegral_count]
  exact lintegral_mono_ae (diag_ae R L)

theorem diag_int:Integrable (fun z=>‖K R L z‖^2) (slab I μ):=by
  refine ⟨(norm_m R L).aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).2 ?_⟩
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (diag_sum R L h).trans_lt ENNReal.ofReal_lt_top

def interaction:Coil (White I) (slab I μ):=⟨K R L,test R L,diag_int R L h⟩

end Slab

end UV.RadialLight
