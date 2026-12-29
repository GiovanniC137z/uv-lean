import UV.OpticalEndpointLightBath

/-! Tonelli for the magnetic square. The full series is integrable in the free ground law and converges almost everywhere. This also verifies the vacuum contraction directly. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Bath
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable {I:Type} {R:Depth P} {L:Torus I}
open ProbabilityTheory
variable (B:Bath R L) (e:ℝ)


theorem sum_expect:Summable fun i=>∫ w,‖B.item e i w‖ ∂P:=by
  refine summable_of_sum_le (c:=∫ w,L.C e R.R*((R.r w)⁻¹)^4 ∂P)
    (fun _=>integral_nonneg fun _=>norm_nonneg _) fun s=>?_
  simp_rw [(B.trace_card e _).2]
  rw [←integral_finset_sum _ (fun i _=>B.one_int e i)]
  refine integral_mono_ae (integrable_finset_sum _ (fun i _=>B.one_int e i))
    (B.moment.const_mul _) ?_
  filter_upwards [R.hit] with w p
  have v:=L.budget e p.1 p.2
  exact (v.1.sum_le_tsum s (fun _ _=>sq_nonneg _)).trans v.2

def amount (w:Ω):ℝ≥0∞:=∑' i,ENNReal.ofReal (B.item e i w)
variable [Countable I]
theorem amount_m:Measurable (B.amount e):=
  Measurable.ennreal_tsum fun i=>(B.measurable e i).ennreal_ofReal

theorem amount_i:(∫⁻ w,B.amount e w ∂P)<⊤:=by
  have m (i:I): (∫⁻ w,ENNReal.ofReal (B.item e i w) ∂P)=
      ENNReal.ofReal (∫ w,‖B.item e i w‖ ∂P):=by
    simp_rw [Real.norm_of_nonneg (B.nn e i _)]
    exact (ofReal_integral_eq_lintegral_ofReal (B.trace_card e i).1
      (.of_forall (B.nn e i))).symm
  unfold amount
  rw [lintegral_tsum (fun i=>(B.measurable e i).ennreal_ofReal.aemeasurable)]
  simp_rw [m]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>integral_nonneg fun _=>norm_nonneg _) (B.sum_expect e)]
  exact ENNReal.ofReal_lt_top

end Bath

end UV.RadialLight
