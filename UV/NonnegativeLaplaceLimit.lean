import UV.NonnegativeCompoundPoisson
import UV.CompactProbabilityLimit

/-! Construction of a nonnegative representing law from actual convergent
Laplace transforms. Compactification by exp(-tau) gives a compact limit, and
the transform at the origin excludes mass at the added point. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
namespace UV

abbrev LaplaceCompactInterval := Icc (0 : ℝ) 1

def laplaceCompactification (τ : ℝ≥0) : LaplaceCompactInterval :=
  ⟨exp (-(τ : ℝ)), exp_nonneg _, exp_le_one_iff.mpr (neg_nonpos.mpr τ.coe_nonneg)⟩

theorem laplaceCompactification_continuous : Continuous laplaceCompactification := by
  unfold laplaceCompactification
  fun_prop

def laplaceCompactPower (u : ℝ) (hu : 0 ≤ u) : C(LaplaceCompactInterval, ℝ) where
  toFun x := (x : ℝ) ^ u
  continuous_toFun := (Real.continuous_rpow_const hu).comp continuous_subtype_val

theorem laplaceCompactPower_integral (μ : Measure ℝ≥0) {u : ℝ} (hu : 0 ≤ u) :
    (∫ x, laplaceCompactPower u hu x ∂μ.map laplaceCompactification) = nnLaplace μ u := by
  rw [integral_map laplaceCompactification_continuous.measurable.aemeasurable (by fun_prop)]
  unfold nnLaplace
  apply integral_congr_ae
  exact Eventually.of_forall (fun τ => by
    change exp (-(τ : ℝ)) ^ u = exp (-(τ : ℝ) * u)
    exact (Real.exp_mul _ _).symm)

theorem nonnegative_laplace_limit_exists {r : ℝ} (hr : 0 < r)
    (μ : ℕ → Measure ℝ≥0) [∀ n, IsProbabilityMeasure (μ n)]
    (hlim : ∀ u : ℝ, 0 < u → Tendsto (fun n => nnLaplace (μ n) u) atTop
      (𝓝 (exp (-(u ^ r))))) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Iio 0) = 0 ∧
      ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r)) := by
  let γ : ℕ → Measure LaplaceCompactInterval := fun n => (μ n).map laplaceCompactification
  haveI (n : ℕ) : IsProbabilityMeasure (γ n) :=
    Measure.isProbabilityMeasure_map laplaceCompactification_continuous.measurable.aemeasurable
  obtain ⟨ν, l, hν, hlne, hlle, hl⟩ := compact_probability_limit γ
  letI := hν
  letI := hlne
  have hmom (u : ℝ) (hu : 0 < u) :
      (∫ x : LaplaceCompactInterval, (x : ℝ) ^ u ∂ν) = exp (-(u ^ r)) := by
    have ht := hl (laplaceCompactPower u hu.le)
    simp only [γ, laplaceCompactPower_integral] at ht
    exact tendsto_nhds_unique ht ((hlim u hu).mono_left hlle)
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let g : LaplaceCompactInterval → ℝ := fun x => if (x : ℝ) = 0 then 0 else 1
  have hgmeas : Measurable g := by
    unfold g
    exact Measurable.ite (measurableSet_eq_fun continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const
  have hgb (x : LaplaceCompactInterval) : 0 ≤ g x ∧ g x ≤ 1 := by
    dsimp only [g]
    split_ifs <;> norm_num
  have hgi : Integrable g ν := by
    apply (integrable_const (1 : ℝ)).mono' hgmeas.aestronglyMeasurable
    exact Eventually.of_forall (fun x => by rw [Real.norm_of_nonneg (hgb x).1]; exact (hgb x).2)
  have ht : Tendsto (fun n => ∫ x : LaplaceCompactInterval, (x : ℝ) ^ d n ∂ν)
      atTop (𝓝 (∫ x, g x ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _x => (1 : ℝ))
    · exact Eventually.of_forall (fun n =>
        ((Real.continuous_rpow_const (hd n).le).comp continuous_subtype_val).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (rpow_nonneg x.property.1 _)]
        exact rpow_le_one x.property.1 x.property.2 (hd n).le))
    · exact integrable_const _
    · exact Eventually.of_forall (fun x => by
        by_cases hx : (x : ℝ) = 0
        · have he (n : ℕ) : (x : ℝ) ^ d n = 0 := by rw [hx, zero_rpow (hd n).ne']
          simpa only [he, g, if_pos hx] using
            (tendsto_const_nhds : Tendsto (fun _n : ℕ => (0 : ℝ)) atTop (𝓝 0))
        · have h := (Real.continuousAt_const_rpow hx).tendsto.comp hdt
          simpa only [rpow_zero, g, if_neg hx] using h)
  have hgone : (∫ x, g x ∂ν) = 1 := by
    have hc : Continuous (fun u : ℝ => exp (-(u ^ r))) :=
      (Real.continuous_rpow_const hr.le).neg.rexp
    have he : Tendsto (fun n => exp (-(d n ^ r))) atTop (𝓝 (1 : ℝ)) := by
      simpa only [zero_rpow hr.ne', neg_zero, exp_zero] using (hc.tendsto 0).comp hdt
    apply tendsto_nhds_unique ht
    simpa only [hmom _ (hd _)] using he
  have hgzero : ∫ x, 1 - g x ∂ν = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hgi, hgone]
    simp
  have hpos : ∀ᵐ x : LaplaceCompactInterval ∂ν, 0 < (x : ℝ) := by
    have hz := (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (hgb x).2)
      ((integrable_const (1 : ℝ)).sub hgi)).mp hgzero
    filter_upwards [hz] with x hx
    have hx0 : (x : ℝ) ≠ 0 := by
      intro he
      simp only [Pi.zero_apply, g, if_pos he, sub_zero] at hx
      norm_num at hx
    exact lt_of_le_of_ne x.property.1 hx0.symm
  let back : LaplaceCompactInterval → ℝ := fun x => -log (x : ℝ)
  have hbmeas : Measurable back := by unfold back; fun_prop
  let ρ := ν.map back
  have hρ : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hbmeas.aemeasurable
  refine ⟨ρ, hρ, ?_, ?_⟩
  · change (ν.map back) (Iio 0) = 0
    rw [Measure.map_apply hbmeas measurableSet_Iio]
    have he : back ⁻¹' Iio (0 : ℝ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hn : 0 ≤ back x := neg_nonneg.mpr (log_nonpos x.property.1 x.property.2)
      exact not_lt_of_ge hn hx
    rw [he, measure_empty]
  · intro u hu
    unfold laplace
    change (∫ τ : ℝ, exp (-τ * u) ∂ν.map back) = _
    rw [integral_map hbmeas.aemeasurable (by fun_prop)]
    rw [← hmom u hu]
    apply integral_congr_ae
    filter_upwards [hpos] with x hx
    dsimp only [back]
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring

end UV
