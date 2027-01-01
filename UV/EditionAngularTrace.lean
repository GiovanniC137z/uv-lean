import UV.EditionAngular
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! From the diagonal return estimate to superconvergence. The measure
includes dt/t, the mass factor, the base average and the bridge law.
The estimate on the diagonal is an upstream input. -/
noncomputable section
namespace UV.AngularWilson
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

theorem bounded_return {p : ℝ → ℝ} {C c : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hs : ∀ t, 0 < t → t ≤ 1 → p t ≤ C / t^N * exp (-(c/t)))
    (hl : ∀ t, 1 ≤ t → p t ≤ C) :
    ∃ B : ℝ, ∀ t, 0 < t → p t ≤ B := by
  refine ⟨max C (C * N.factorial / c^N),fun t ht => ?_⟩
  rcases le_total 1 t with h|h
  · exact (hl t h).trans (le_max_left ..)
  refine (hs t ht h).trans (le_max_of_le_right ?_)
  have a := pow_div_factorial_le_exp (c/t) (by positivity) N
  rw [div_pow] at a
  have hf : 0 < (N.factorial:ℝ) := by positivity
  rw [exp_neg,←div_eq_mul_inv]
  field_simp at a ⊢
  nlinarith [mul_le_mul_of_nonneg_left a hC]

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {T : Ω → ℝ}

theorem duration_sq (hT : Measurable T) {m : ℝ} (hm : 0<m)
    {p : ℝ → ℝ} (hp : Measurable p) (hn : ∀ t, 0<t → 0≤p t)
    {C c : ℝ} {N : ℕ} (hC : 0 ≤ C) (hc : 0 < c)
    (hs : ∀ t, 0 < t → t ≤ 1 → p t ≤ C / t^N * exp (-(c/t)))
    (hl : ∀ t, 1 ≤ t → p t ≤ C)
    (hmap : ρ.map T = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun t => ENNReal.ofReal (exp (-m*t) * p t / t))) :
    Integrable (fun w => T w ^ 2) ρ := by
  obtain ⟨B,hB⟩ := bounded_return hC hc hs hl
  have he : IntegrableOn (fun t : ℝ => t * exp (-m*t)) (Ioi 0) := by
    simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=1) (s:=1) (b:=m) (by norm_num) le_rfl hm
  have hi : Integrable (fun t : ℝ => t^2) (ρ.map T) := by
    rw [hmap,integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine (he.mul_const B).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    have h := hn t ht
    simp only [smul_eq_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ exp (-m*t)*p t/t),
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ exp (-m*t)*p t/t*t^2)]
    field_simp
    exact hB t ht
  exact hi.comp_measurable hT

/-- If the bridge is observed only while alive, each time marginal
misses the equator a.s. This formulation permits varying durations. -/
theorem paths [SFinite ρ] (X v : Ω → ℝ → ℝ)
    (hj : Measurable (fun wh : Ω × ℝ => deriv (X wh.1) wh.2))
    (hT : Measurable T)
    (he : ∀ h : ℝ, 0<h → ∀ᵐ w ∂ρ, h < T w → deriv (X w) h ≠ 0)
    (hp : ∀ᵐ w ∂ρ, Continuous (X w) ∧ ContinuousOn (deriv (X w)) (Ioo 0 (T w)) ∧
       Measurable (v w) ∧ IntegrableOn (v w) (Ioo 0 (T w))) :
    ∀ᵐ w ∂ρ, Tendsto (mark (T w) (X w) (v w)) (cocompact ℝ) (𝓝 0) := by
  have h : ∀ᵐ w ∂ρ, ∀ᵐ t ∂volume, t ∈ Ioo 0 (T w) → deriv (X w) t ≠ 0 := by
    apply (Measure.ae_ae_comm (p := fun w t => t ∈ Ioo 0 (T w) → deriv (X w) t ≠ 0) ?_).mpr
    · filter_upwards with t
      by_cases ht : 0 < t
      · filter_upwards [he t ht] with w hw using fun h => hw h.2
      · exact ae_of_all _ fun _ h => (ht h.1).elim
    · simp only [mem_Ioo,imp_iff_not_or]
      exact ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hT.comp measurable_fst))).compl.union
        (hj (measurableSet_singleton (0:ℝ)).compl)
  filter_upwards [h,hp] with w hw hwp
  exact mark_decay hwp.1 hwp.2.1 ((ae_restrict_iff' measurableSet_Ioo).mpr hw)
    hwp.2.2.1 hwp.2.2.2

end UV.AngularWilson
