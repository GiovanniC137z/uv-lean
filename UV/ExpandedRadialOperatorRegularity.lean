import UV.ExpandedRadialOperatorEnergy

/-! Smooth forcing gives a smooth Green response in the interior. The
proof differentiates the two explicit primitives, so no regularity of
the singular endpoint is postulated. -/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open scoped ContDiff

namespace UV.ExpandedRadialOperator

theorem barrier_smooth_interior (c : ℝ) :
    ContDiffOn ℝ ∞ (barrier c) (Ioo 0 1) := by
  unfold barrier
  exact (contDiffOn_id.pow 2).mul
    ((contDiffOn_const.div (contDiffOn_id.pow 3)
      (fun _ hx => pow_ne_zero 3 hx.1.ne')).exp)

theorem rightSolution_smooth_interior (c : ℝ) :
    ContDiffOn ℝ ∞ (rightSolution c) (Ioo 0 1) :=
  (barrier_smooth_interior (-c)).sub (contDiffOn_const.mul (barrier_smooth_interior c))

theorem greenApplied_smooth_interior {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) : ContDiffOn ℝ ∞ (greenApplied c f) (Ioo 0 1) := by
  let U := fun x => ∫ s in (0 : ℝ)..x, barrier c s * f s
  let V := fun x => ∫ s in x..(1 : ℝ), rightSolution c s * f s
  have hmL : ContinuousOn (fun s => barrier c s * f s) (Ioi 0) :=
    fun s hs => ((barrier_gradient c hs).continuousAt.mul hf.continuous.continuousAt).continuousWithinAt
  have hmR : ContinuousOn (fun s => rightSolution c s * f s) (Ioi 0) :=
    fun s hs => ((right_hasDerivAt c hs).continuousAt.mul hf.continuous.continuousAt).continuousWithinAt
  have hU (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt U (barrier c r * f r) r := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.1.le]
      exact (barrier_continuous hc).mul hf.continuous.continuousOn
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hmL r hr.1
    · exact (barrier_gradient c hr.1).continuousAt.mul hf.continuous.continuousAt
  have hV (r : ℝ) (hr : r ∈ Ioo 0 1) : HasDerivAt V (-(rightSolution c r * f r)) r := by
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2.le]
      exact hmR.mono (fun _ ht => hr.1.trans_le ht.1)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hmR r hr.1
    · exact (right_hasDerivAt c hr.1).continuousAt.mul hf.continuous.continuousAt
  have hUS : ContDiffOn ℝ ∞ U (Ioo 0 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr => (hU r hr).differentiableAt.differentiableWithinAt,
      ((barrier_smooth_interior c).mul hf.contDiffOn).congr (fun r hr => (hU r hr).deriv)⟩
  have hVS : ContDiffOn ℝ ∞ V (Ioo 0 1) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr => (hV r hr).differentiableAt.differentiableWithinAt,
      ((rightSolution_smooth_interior c).mul hf.contDiffOn).neg.congr (fun r hr => (hV r hr).deriv)⟩
  exact (((rightSolution_smooth_interior c).mul hUS).add
    ((barrier_smooth_interior c).mul hVS)).div_const (6*c)

theorem greenResponse_smooth_interior {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (greenResponse c (regularRadial f hf.continuous)) (Ioo 0 1) :=
  (greenApplied_smooth_interior hc f hf).congr
    (fun _ hr => greenResponse_at_continuous hc _ f hf.continuous (regularRadial_coe f hf.continuous) hr)

/-- Multiplying an interior-smooth function by a smooth cutoff supported
inside the interval produces an actual globally smooth test. -/
theorem cutoff_smooth {u χ : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Ioo 0 1)) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ Ioo 0 1) : ContDiff ℝ ∞ (fun r => χ r * u r) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hu.contDiffAt (isOpen_Ioo.mem_nhds (hs hr)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hr] with x hx
    change χ x = 0 at hx
    simp [hx]

end UV.ExpandedRadialOperator
