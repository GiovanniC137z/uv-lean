import UV.KernelInterpolation
import UV.QEDTail

/-! A nonzero limiting scalar factor cannot make the actual zero-transfer
bare QED tensor absolutely integrable. This includes the literal first and
second kernel-switch derivatives and the kernel-off subtraction. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Matrix.Norms.Elementwise

namespace UV

def scalarFactorQEDTensor (h : ℝ → ℝ) (m : ℝ) (μ ν : Fin 4)
    (k : DiracMomentum) : ℂ :=
  (h (‖k‖ ^ 2) : ℂ) * Matrix.trace (bareWardLine m k μ * bareWardLine m k ν)

theorem qed_regularized_constant_not_integrable :
    ¬ Integrable (fun k : DiracMomentum => 1 / (1 + ‖k‖ ^ 2) : DiracMomentum → ℝ) := by
  intro hi
  have h := qedTail_square_integrable_of_regularized_radial
    (F := fun _ => 1) continuous_const (by simpa using hi)
  have hfinite : IsFiniteMeasure (volume.restrict (Ioi (0 : ℝ))) := by
    apply (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp
    simpa only [one_pow] using h
  have hh := hfinite.measure_univ_lt_top
  simp only [Measure.restrict_apply_univ, Real.volume_Ioi, lt_self_iff_false] at hh

theorem scalarFactorQEDTensor_not_all_integrable {h : ℝ → ℝ} {c m : ℝ}
    (hl : Tendsto h atTop (𝓝 c)) (hc : c ≠ 0) (hm : 0 ≤ m) :
    ¬ ∀ μ ν, Integrable (scalarFactorQEDTensor h m μ ν) := by
  intro hi
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hevent : ∀ᶠ u : ℝ in atTop, |c| / 2 ≤ |h u| := by
    have hh := (hl.abs.eventually (eventually_gt_nhds (show |c| / 2 < |c| by linarith)))
    exact hh.mono (fun _ hu => hu.le)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hevent
  have hsum : Integrable (fun k : DiracMomentum =>
      ∑ μ, scalarFactorQEDTensor h m μ μ k) :=
    integrable_finset_sum _ (fun μ _ => hi μ μ)
  let G : DiracMomentum → ℝ := fun k => 1 / (1 + ‖k‖ ^ 2)
  have hG : Continuous G := by
    dsimp [G]
    apply Continuous.div continuous_const (by fun_prop)
    intro k
    positivity
  let K : ℝ := max (max U 1) m + 1
  have hK1 : 1 < K := by dsimp [K]; linarith [le_max_left (max U 1) m, le_max_right U 1]
  have hKU : U < K := by dsimp [K]; linarith [le_max_left (max U 1) m, le_max_left U 1]
  have hKm : m < K := by dsimp [K]; linarith [le_max_right (max U 1) m]
  have hlocal : IntegrableOn G (closedBall (0 : DiracMomentum) K) :=
    hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have htail : IntegrableOn G (closedBall (0 : DiracMomentum) K)ᶜ := by
    apply ((hsum.norm.const_mul (4 / |c|)).integrableOn).mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with k hk
    have hkr : K < ‖k‖ := by
      simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hk
    have hkpos : 0 < ‖k‖ := by linarith
    have hku : U ≤ ‖k‖ ^ 2 := by nlinarith
    have htr := bare_ward_trace_sum_tail_lower hm (0 : DiracMomentum) k hkpos
      (by simp [hkpos.le]) (by linarith)
    simp only [add_zero] at htr
    have hnorm : ‖∑ μ, scalarFactorQEDTensor h m μ μ k‖ =
        |h (‖k‖ ^ 2)| * ‖∑ μ, Matrix.trace (bareWardLine m k μ * bareWardLine m k μ)‖ := by
      simp only [scalarFactorQEDTensor, ← Finset.mul_sum, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have hlow := mul_le_mul (hU _ hku) htr (by positivity : 0 ≤ 1 / (2 * ‖k‖ ^ 2))
      (abs_nonneg (h (‖k‖ ^ 2)))
    have hscaled := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 4 / |c|)
    have hcancel : (4 / |c|) * (|c| / 2 * (1 / (2 * ‖k‖ ^ 2))) = 1 / ‖k‖ ^ 2 := by
      field_simp
      norm_num
    have hrad : 1 / (1 + ‖k‖ ^ 2) ≤ 1 / ‖k‖ ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    rw [hcancel] at hscaled
    change ‖1 / (1 + ‖k‖ ^ 2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (1 + ‖k‖ ^ 2))]
    exact hrad.trans hscaled
  apply qed_regularized_constant_not_integrable
  have hall := hlocal.union htail
  simpa only [union_compl_self, integrableOn_univ] using hall

theorem oqed_interpolation_first_tensor_not_all_integrable {a m : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (M : ℝ) :
    ¬ ∀ μ ν, Integrable (scalarFactorQEDTensor
      (fun u => deriv (fun t : ℝ => affineKernelInterpolation (kernel a M) t u ^ 2) 0)
      m μ ν) :=
  scalarFactorQEDTensor_not_all_integrable (oqed_affineInterpolation_first_limit ha M)
    (by norm_num) hm

theorem oqed_interpolation_second_tensor_not_all_integrable {a m : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (M t : ℝ) :
    ¬ ∀ μ ν, Integrable (scalarFactorQEDTensor
      (fun u => deriv (deriv (fun s : ℝ =>
        affineKernelInterpolation (kernel a M) s u ^ 2)) t) m μ ν) :=
  scalarFactorQEDTensor_not_all_integrable (oqed_affineInterpolation_second_limit ha M t)
    (by norm_num) hm

theorem oqed_kernel_off_tensor_not_all_integrable {a m : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (M : ℝ) :
    ¬ ∀ μ ν, Integrable (scalarFactorQEDTensor (fun u => kernel a M u ^ 2 - 1) m μ ν) :=
  scalarFactorQEDTensor_not_all_integrable (oqed_kernel_off_difference_limit ha M)
    (by norm_num) hm

theorem oqed_interpolation_tensor_not_all_integrable {a m t : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (ht : t ≠ 1) (M : ℝ) :
    ¬ ∀ μ ν, Integrable (bareWardTensor (affineKernelInterpolation (kernel a M) t)
      m 0 μ ν) := by
  have hh := scalarFactorQEDTensor_not_all_integrable
    ((oqed_affineInterpolation_ultraviolet ha M t).pow 2)
    (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm ht))) hm
  intro hi
  apply hh
  intro μ ν
  exact (hi μ ν).congr (Eventually.of_forall fun k => by
    simp only [bareWardTensor, scalarFactorQEDTensor, add_zero, pow_two])

end UV
