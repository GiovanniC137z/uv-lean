import UV.LaplaceMellinMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Every finite positive law with the stated stretched-exponential transform
has mass arbitrarily close to zero. This derives the general support assertion
from the transform, and does not claim to construct the representing law. -/

noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

namespace UV

theorem finite_laplace_gap_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) (hgap : ∀ᵐ τ ∂ρ, δ ≤ τ) :
    laplace ρ u ≤ ρ.real univ * exp (-δ * u) := by
  have hi : Integrable (fun τ : ℝ => exp (-τ * u)) ρ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [hgap] with τ hτ
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hδ.le.trans hτ)) hu
  have hb : laplace ρ u ≤ ∫ _τ : ℝ, exp (-δ * u) ∂ρ := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [hgap] with τ hτ
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hτ) hu
  simpa only [integral_const, smul_eq_mul] using hb

theorem stretched_laplace_no_positive_gap (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hneg : ρ (Iio 0) = 0)
    (hrep : ∀ u : ℝ, 0 < u → laplace ρ u = exp (-(u ^ r)))
    {δ : ℝ} (hδ : 0 < δ) : 0 < ρ (Ioo 0 δ) := by
  by_contra hn
  have hzero := (stretched_laplace_source_inverseMoments ρ hr hneg hrep).1
  have hI : ρ (Ioo 0 δ) = 0 := le_antisymm (not_lt.mp hn) (zero_le _)
  have hp : ∀ᵐ τ ∂ρ, 0 ≤ τ := by
    rw [ae_iff]
    simpa only [not_le] using hneg
  have hz : ∀ᵐ τ ∂ρ, τ ≠ 0 := by
    simpa only [mem_singleton_iff] using (measure_eq_zero_iff_ae_notMem.mp hzero)
  have hnot : ∀ᵐ τ ∂ρ, τ ∉ Ioo 0 δ := measure_eq_zero_iff_ae_notMem.mp hI
  have hgap : ∀ᵐ τ ∂ρ, δ ≤ τ := by
    filter_upwards [hp, hz, hnot] with τ hτ hτ0 hnτ
    have hτpos : 0 < τ := lt_of_le_of_ne hτ hτ0.symm
    exact le_of_not_gt (fun hτδ => hnτ ⟨hτpos, hτδ⟩)
  have hpow : Tendsto (fun u : ℝ => u ^ (r - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hr1)
  have hsmall : ∀ᶠ u : ℝ in atTop, u ^ (r - 1) < δ / 2 :=
    hpow.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))
  have heg : Tendsto (fun u : ℝ => exp ((δ / 2) * u)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_const_mul_atTop_of_pos (by linarith : (0 : ℝ) < δ / 2)).mpr tendsto_id)
  have hlarge := heg.eventually (eventually_gt_atTop (ρ.real univ))
  obtain ⟨u, hu, hpu, heu⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hsmall.and hlarge)).exists
  rw [Real.rpow_sub_one hu.ne'] at hpu
  have hlinear : u ^ r < δ / 2 * u := (div_lt_iff₀ hu).mp hpu
  have hb := finite_laplace_gap_bound ρ hδ hu.le hgap
  rw [hrep u hu] at hb
  have hbound : exp ((δ / 2) * u) ≤ ρ.real univ := by
    calc
      _ ≤ exp (δ * u - u ^ r) := Real.exp_le_exp.mpr (by nlinarith)
      _ = exp (δ * u) * exp (-(u ^ r)) := by rw [← Real.exp_add]; congr 1
      _ ≤ exp (δ * u) * (ρ.real univ * exp (-δ * u)) :=
        mul_le_mul_of_nonneg_left hb (exp_nonneg _)
      _ = ρ.real univ := by
        rw [show -δ * u = -(δ * u) by ring, Real.exp_neg]
        field_simp
  exact (not_lt_of_ge hbound) heu

end UV
