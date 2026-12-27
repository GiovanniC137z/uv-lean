import UV.ZeroRayEnvelope

/-! In the shared depth model the variance summand of the inverted
fourth-order response has its full positive limit. Here the two-mark
kernel is evaluated on the actual reciprocal lattice, with every contact.
There are no abstract Riemann, variance, or domination hypotheses. -/

noncomputable section
open MeasureTheory Filter ProbabilityTheory Real
open scoped Topology
namespace UV.RelativeSoft

open private softVariance_of_dominated_convergence from UV.ContinueRelativeVarianceLimit

variable {μ : Measure Depth} [IsProbabilityMeasure μ] {κ α m : ℝ}

def sampledRay (κ α m z R : ℝ) (j : Fin 4) (r : Depth) :=
  rayBox κ α m z R r (softRayIndex j / R)

theorem sampledRay_L2 (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ) (z : ℝ) :
    ∃ M : Depth → ℝ, MemLp M 2 μ ∧
      (∀ R : ℝ, 1 ≤ R → ∀ j, MemLp (sampledRay κ α m z R j) 2 μ) ∧
      (∀ R : ℝ, 1 ≤ R → ∀ j r, |sampledRay κ α m z R j r| ≤ M r) ∧
      MemLp (commonDepthContinuumCoeff κ α m z) 2 μ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨C,hC,H⟩ := rayBox_bound hκ hα hm hN.le z 4 (by norm_num)
  let M := fun r : Depth => C * (1 + ((r : ℝ)⁻¹) ^ N)
  have hM : MemLp M 2 μ := softEnvelope_memLp_of_inverseMoments hμ N C
  have bd (R : ℝ) (hR : 1 ≤ R) (j : Fin 4) (r : Depth) :
      |sampledRay κ α m z R j r| ≤ M r := by
    have ht : |softRayIndex j / R| ≤ 4 := by
      have hp := zero_lt_one.trans_le hR
      rw [abs_of_pos (div_pos (softRayIndex_pos j) hp), div_le_iff₀ hp]
      have hj : (j.val : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
      unfold softRayIndex
      linarith
    exact (H R hR r _ ht).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hC)
  have measurable (R : ℝ) (hR : 0 < R) (j : Fin 4) : AEStronglyMeasurable (sampledRay κ α m z R j) μ :=
    (rayBox_measurable hκ hm α z R (softRayIndex j / R) hR).aestronglyMeasurable
  refine ⟨M,hM,fun R hR j => hM.mono' (measurable R (zero_lt_one.trans_le hR) j)
    (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using bd R hR j r),bd,?_⟩
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlim (r : Depth) :
      Tendsto (fun R => sampledRay κ α m z R 0 r) atTop
        (𝓝 (commonDepthContinuumCoeff κ α m z r)) := rayBox_limit hκ hm α z r 0
  have hmeas : AEStronglyMeasurable (commonDepthContinuumCoeff κ α m z) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => measurable ((n : ℝ) + 1) (by positivity) 0)
      (ae_of_all _ fun r => (hlim r).comp hR)
  refine hM.mono' hmeas (ae_of_all _ fun r => ?_)
  apply le_of_tendsto (hlim r).norm
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h
  simpa only [Real.norm_eq_abs] using bd R h 0 r

theorem sampledRay_variance (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (z : ℝ) (j : Fin 4) :
    Tendsto (fun R => variance (sampledRay κ α m z R j) μ) atTop
      (𝓝 (variance (commonDepthContinuumCoeff κ α m z) μ)) := by
  obtain ⟨M,hM,hi,hb,hk⟩ := sampledRay_L2 hκ hα hm hμ z
  exact softVariance_of_dominated_convergence hM hk
    ((eventually_ge_atTop (1 : ℝ)).mono fun R h => hi R h j)
    ((eventually_ge_atTop (1 : ℝ)).mono fun R h => ae_of_all _ (hb R h j))
    (ae_of_all _ fun r => rayBox_limit hκ hm α z r j)

/-- The variance term alone already has the positive rescaled limit.
Controlling the other two terms of the full fourth-order coefficient is
a separate step. -/
theorem variance_summand_limit (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (htip : ChargesDepthTip μ) {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j *
      (variance (sampledRay κ α m z R j) μ / (softRayIndex j / R) ^ 2)) atTop
      (𝓝 ((25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ)) ∧
    0 < (25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ := by
  constructor
  · have h : Tendsto (fun R => ∑ j, softRayWeight j / softRayIndex j ^ 2 *
        variance (sampledRay κ α m z R j) μ) atTop
        (𝓝 ((25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ)) := by
      rw [← softRay_inverse_square_weights, Finset.sum_mul]
      exact tendsto_finset_sum _ fun j _ =>
        (sampledRay_variance hκ hα hm hμ z j).const_mul _
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := (softRayIndex_pos j).ne'
    field_simp
  · obtain ⟨_,_,_,_,hk⟩ := sampledRay_L2 hκ hα hm hμ z
    apply mul_pos (by norm_num)
    exact softVariance_pos_of_squared_width htip hk hκ hα
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hz))
        (by positivity)) (commonDepthContinuumCoeff_tip hκ hα m z)

end UV.RelativeSoft
