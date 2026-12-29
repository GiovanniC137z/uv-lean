import UV.HeatLinkScoreDerivatives

/-! Differentiate a bounded smooth weight twice inside the free probability. The direction can be tested against any integrable scalar observation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W : Ω → ℝ → ℝ} {L : Ω → ℝ}

structure Regular (μ : Measure Ω) (W : Ω → ℝ → ℝ) : Prop where
  measurable : ∀ t, AEStronglyMeasurable (fun x => W x t) μ
  smooth : ∀ x, ContDiff ℝ ∞ (W x)
  bound : ∀ n, ∃ c, ∀ x t, ‖iteratedDeriv n (W x) t‖ ≤ c

namespace Regular
variable (h : Regular μ W)
include h

omit [IsFiniteMeasure μ] in
theorem step (k : ℕ) (x : Ω) (t : ℝ) :
    HasDerivAt (iteratedDeriv k (W x)) (iteratedDeriv (k+1) (W x) t) t := by
  rw [iteratedDeriv_succ]
  exact ((h.smooth x).differentiable_iteratedDeriv k
    (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) t).hasDerivAt

omit [IsFiniteMeasure μ] in
theorem jet_meas (k : ℕ) (t : ℝ) :
    AEStronglyMeasurable (fun x => iteratedDeriv k (W x) t) μ := by
  induction k generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using h.measurable t
  | succ n ih =>
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] t)
      (f:=fun y x => (iteratedDeriv n (W x) y - iteratedDeriv n (W x) t) * (y-t)⁻¹)
      (fun y => ((ih y).sub (ih t)).mul aestronglyMeasurable_const) ?_
    exact ae_of_all _ fun x => (hasDerivAt_iff_tendsto_slope.mp (h.step n x t)).congr
      (fun y => by rw [slope_def_field,div_eq_mul_inv])

omit [IsFiniteMeasure μ] in
theorem test_int (l : Integrable L μ) (k : ℕ) (t : ℝ) :
    Integrable (fun x => L x * iteratedDeriv k (W x) t) μ := by
  obtain ⟨c,hc⟩ := h.bound k
  refine (l.norm.mul_const c).mono' (l.1.mul (h.jet_meas k t)) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hc x t) (norm_nonneg _)

omit [IsFiniteMeasure μ] in
theorem test_step (l : Integrable L μ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r => ∫ x, L x * iteratedDeriv k (W x) r ∂μ)
      (∫ x, L x * iteratedDeriv (k+1) (W x) t ∂μ) t := by
  obtain ⟨c,hc⟩ := h.bound (k+1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r x => L x * iteratedDeriv k (W x) r)
    (F':=fun r x => L x * iteratedDeriv (k+1) (W x) r)
    (bound:=fun x => ‖L x‖ * c) zero_lt_one
    (.of_forall fun r => (h.test_int l k r).1)
    (h.test_int l k t) (h.test_int l (k+1) t).1
    (ae_of_all _ fun x r _ => (norm_mul ..).le.trans
      (mul_le_mul_of_nonneg_left (hc x r) (norm_nonneg _)))
    (l.norm.mul_const c) (ae_of_all _ fun x r _ => (h.step k x r).const_mul (L x))).2

theorem mass_step (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r => ∫ x, iteratedDeriv k (W x) r ∂μ)
      (∫ x, iteratedDeriv (k+1) (W x) t ∂μ) t := by
  simpa only [one_mul] using h.test_step (integrable_const (1:ℝ)) k t

theorem mass_int (k : ℕ) (t : ℝ) :
    Integrable (fun x => iteratedDeriv k (W x) t) μ := by
  simpa only [one_mul] using h.test_int (integrable_const (1:ℝ)) k t

end Regular


end UV.HeatBulk.Score
