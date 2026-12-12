import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A common bounded observation suffices to witness strict negativity
of a weighted two-observation expectation. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace UV.CarrierTilt

theorem bounded_truncation {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (X Y K : S → ℝ) (f : ℝ → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hK : Measurable K) (hf : Measurable f)
    (hneg : (∫ z, f (X z) * f (Y z) * K z ∂μ) < 0) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      (∫ z, g (X z) * g (Y z) * K z ∂μ) < 0 := by
  let F := fun z => f (X z) * f (Y z) * K z
  have hi : Integrable F μ := by
    by_contra hn
    exact (ne_of_lt hneg) (integral_undef hn)
  let g := fun (n : ℕ) x => if |f x| ≤ n then f x else 0
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf) measurable_const) hf measurable_const
  let G := fun n z => g n (X z) * g n (Y z) * K z
  have hlim : Tendsto (fun n => ∫ z, G n z ∂μ) atTop (𝓝 (∫ z, F z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence _ _ hi.norm
    · intro n
      filter_upwards with z
      unfold G g F
      split_ifs <;> simp only [mul_zero,zero_mul,norm_zero,le_refl,norm_nonneg]
    · filter_upwards with z
      obtain ⟨N,hN⟩ := exists_nat_ge (max |f (X z)| |f (Y z)|)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hh := max_le_iff.mp (hN.trans (Nat.cast_le.mpr hn))
      simp only [G,g,F,if_pos hh.1,if_pos hh.2]
    · intro n
      exact ((((hg n).comp hX).mul ((hg n).comp hY)).mul hK).aestronglyMeasurable
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hneg)).exists
  refine ⟨g n,hg n,⟨n,fun x => ?_⟩,hn⟩
  unfold g
  split
  · assumption
  · rw [abs_zero]
    exact Nat.cast_nonneg _

end UV.CarrierTilt
