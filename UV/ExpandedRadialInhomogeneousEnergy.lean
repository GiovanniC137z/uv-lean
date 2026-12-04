import UV.ExpandedRadialTipBarrier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual finite Dirichlet energy for continuous-forcing Green solutions.
The singular-endpoint derivative bound is derived by comparison, and the
energy identity follows from the fundamental theorem of calculus. -/

noncomputable section

open Set MeasureTheory Real

namespace UV.ExpandedRadialTipBarrier

open UV.CollarEigenmode

private theorem integral_energy_algebra (μ : Measure ℝ)
    (u g G w f V : ℝ → ℝ) (hgg : g =ᵐ[μ] G)
    (hw : ∀ r, w r = V r * u r - f r)
    (hG2 : Integrable (fun r => G r ^ 2) μ)
    (hUW : Integrable (fun r => u r * w r) μ)
    (hUF : Integrable (fun r => u r * f r) μ)
    (hzero : (∫ r, G r ^ 2 + u r * w r ∂μ) = 0) :
    Integrable (fun r => g r ^ 2 + V r * u r ^ 2) μ ∧
      (∫ r, g r ^ 2 + V r * u r ^ 2 ∂μ) = ∫ r, u r * f r ∂μ := by
  have heq : (fun r => g r ^ 2 + V r * u r ^ 2) =ᵐ[μ]
      (fun r => (G r ^ 2 + u r * w r) + u r * f r) := by
    filter_upwards [hgg] with r hr
    rw [hr, hw r]
    ring
  have hsum : Integrable (fun r => G r ^ 2 + u r * w r) μ := hG2.add hUW
  have hall : Integrable (fun r => (G r ^ 2 + u r * w r) + u r * f r) μ := hsum.add hUF
  refine ⟨hall.congr heq.symm, ?_⟩
  calc
    (∫ r, g r ^ 2 + V r * u r ^ 2 ∂μ) =
        ∫ r, (G r ^ 2 + u r * w r) + u r * f r ∂μ := integral_congr_ae heq
    _ = (∫ r, G r ^ 2 + u r * w r ∂μ) + ∫ r, u r * f r ∂μ :=
      integral_add (f := fun r => G r ^ 2 + u r * w r) (g := fun r => u r * f r) hsum hUF
    _ = ∫ r, u r * f r ∂μ := by rw [hzero, zero_add]

theorem inhomogeneous_energy_identity
    (u g f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hC : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (hf : ContinuousOn f (Icc 0 1))
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo 0 1,
      HasDerivAt g (potential (3 * c) r * u r - f r) r) :
    IntegrableOn (fun r => g r ^ 2 + potential (3 * c) r * u r ^ 2) (Ioo 0 1) ∧
    (∫ r in Ioo (0 : ℝ) 1, g r ^ 2 + potential (3 * c) r * u r ^ 2) =
      ∫ r in Ioo (0 : ℝ) 1, u r * f r := by
  obtain ⟨K, G, hG, heq⟩ :=
    exists_lipschitz_gradient_extension u g f hc hC h0 hf hdu hdg
  obtain ⟨C, _, hbound⟩ :=
    exists_bounded_inhomogeneous_second_derivative u g f hc hC h0 hf hdu hdg
  let w : ℝ → ℝ := fun r => potential (3 * c) r * u r - f r
  have hV : ContinuousOn (potential (3 * c)) (Ioo (0 : ℝ) 1) := by
    exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero 2 (ne_of_gt hr.1))).add
      (continuousOn_const.div (continuousOn_id.pow 8)
        (fun r hr => pow_ne_zero 8 (ne_of_gt hr.1)))
  have hW : ContinuousOn w (Ioo (0 : ℝ) 1) :=
    (hV.mul (hC.mono Ioo_subset_Icc_self)).sub (hf.mono Ioo_subset_Icc_self)
  have hWi : IntegrableOn w (Ioo (0 : ℝ) 1) := by
    apply IntegrableOn.of_bound (by simp [Real.volume_Ioo])
      (hW.aestronglyMeasurable measurableSet_Ioo) C
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simpa only [Real.norm_eq_abs] using hbound r hr
  obtain ⟨U, hU⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have hUW : IntegrableOn (fun r => u r * w r) (Ioo (0 : ℝ) 1) := by
    apply hWi.bdd_mul' ((hC.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hU r ⟨hr.1.le, hr.2.le⟩
  have hUF : IntegrableOn (fun r => u r * f r) (Ioo (0 : ℝ) 1) :=
    (hC.mul hf).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hG2 : IntegrableOn (fun r => G r ^ 2) (Ioo (0 : ℝ) 1) :=
    (hG.continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hderiv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => u x * G x) (G r ^ 2 + u r * w r) r := by
    have hGd : HasDerivAt G (w r) r := by
      apply (hdg r hr).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact (heq hx).symm
    convert (hdu r hr).mul hGd using 1
    rw [heq hr]
    ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) (hC.mul hG.continuous.continuousOn) hderiv
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (show (0 : ℝ) ≤ 1 by norm_num)).mpr
      (hG2.add hUW))
  have hzero : (∫ r in Ioo (0 : ℝ) 1, G r ^ 2 + u r * w r) = 0 := by
    simpa [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      integral_Ioc_eq_integral_Ioo, h0, h1] using hF
  have hgg : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact heq hr
  exact integral_energy_algebra (volume.restrict (Ioo (0 : ℝ) 1))
    u g G w f (potential (3 * c)) hgg (fun _ => rfl) hG2 hUW hUF hzero

end UV.ExpandedRadialTipBarrier
