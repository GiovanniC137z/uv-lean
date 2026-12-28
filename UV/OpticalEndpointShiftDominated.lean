import UV.OpticalEndpointShiftLog

/-! Control an integrated series by a summable scalar sequence uniformly on a finite slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow
theorem integrated_series {T:ℝ} (ht:0<T) {f:ℕ→ℝ→ℂ} {g:ℝ→ℂ} {c:ℕ→ℝ}
    (a:∀ n,Measurable (f n)) (b:Summable c)
    (e:∀ n,∀ t∈Icc (0:ℝ) T,‖f n t‖≤c n)
    (s:∀ t∈Icc (0:ℝ) T,HasSum (fun n=>f n t) (g t)) :
    HasSum (fun n=>∫ t in Ioc 0 T,f n t) (∫ t in (0:ℝ)..T,g t) := by
  let μ:= (volume:Measure ℝ).restrict (Ioc 0 T)
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have p (n:ℕ) : ∀ᵐ t ∂μ,‖f n t‖≤c n :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t h=>e n t (Ioc_subset_Icc_self h)
  have i (n:ℕ):Integrable (f n) μ:=Integrable.of_bound (a n).aestronglyMeasurable (c n) (p n)
  have h:Summable (fun n=>∫ t,‖f n t‖ ∂μ):=by
    refine Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
      (fun n=>?_) (b.mul_left (μ.real univ))
    exact (integral_mono_ae (i n).norm (integrable_const (c n)) (p n)).trans_eq
      (by rw [integral_const,smul_eq_mul])
  rw [intervalIntegral.integral_of_le ht.le]
  have z:(∫ t,∑' n,f n t ∂μ)=(∫ t,g t ∂μ):=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioc] with t h
    exact (s t (Ioc_subset_Icc_self h)).tsum_eq
  exact z ▸ hasSum_integral_of_summable_integral_norm i h

end Flow

end UV.OpticalMoment
