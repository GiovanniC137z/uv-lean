import UV.ContinueNormalLatticePackets
import UV.MarkedRootWord

/-! The four-dimensional sampling loss is uniform in the center. -/
noncomputable section
open Real MeasureTheory MeasureTheory.Measure
namespace UV.MarkedRoot

theorem lattice_statistics (b : NormalReciprocalBasis) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ s : OSFourSpace,
      let q := fun k : NormalReciprocalLattice b => normalPacketWeight (σ • ((k:OSFourSpace)+s))
      Summable q ∧ (∑' k, q k) ≤ B*(σ^4)⁻¹ := by
  haveI : Countable (NormalReciprocalLattice b) :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range (fun i : Fin 4 => b i))))
  obtain ⟨B,hB,h⟩ := normal_lattice_scaled_packet_shifts b
  refine ⟨B,hB,?_⟩
  intro σ hs hs1 s q
  let g := fun k => normalPacketWeight (σ • (k+s))
  have hg : Measurable g := by unfold g normalPacketWeight; fun_prop
  obtain ⟨i,e⟩ := h σ hs hs1 s
  have hc : AEMeasurable (fun k : NormalReciprocalLattice b => (k:OSFourSpace)) count :=
    measurable_subtype_coe.aemeasurable
  have j := (integrable_map_measure hg.aestronglyMeasurable hc).mp i
  refine ⟨(integrable_count_iff.mp j).congr (fun k => Real.norm_of_nonneg
    (by change 0 ≤ g (k:OSFourSpace);unfold g normalPacketWeight; positivity)),?_⟩
  change (∫ k, g k ∂normalLatticeMeasure b) ≤ B*(σ^4)⁻¹ at e
  rw [normalLatticeMeasure,integral_map hc hg.aestronglyMeasurable] at e
  have v := integral_countable' j
  simp only [Function.comp_apply,real_def,count_singleton,ENNReal.toReal_one,one_smul] at v
  rw [v] at e
  exact e

theorem sizes {t : ℝ} (ht : 0 < t) (u : ℕ) :
    let σ := min 1 (√t)
    0 < σ ∧ σ ≤ 1 ∧ σ^2 ≤ t ∧ (σ^4)⁻¹ ≤ 1+t^(-2:ℝ) ∧
    (σ^u)⁻¹ ≤ 1+t^(-(u:ℝ)/2) := by
  intro σ
  have hp : 0 < σ := lt_min zero_lt_one (sqrt_pos.mpr ht)
  have hs : σ^2 ≤ t := (pow_le_pow_left₀ hp.le (min_le_right _ _) 2).trans_eq (sq_sqrt ht.le)
  refine ⟨hp,min_le_left _ _,hs,?_⟩
  rcases min_choice (1:ℝ) (√t) with h|h
  · simp only [σ,h,one_pow,inv_one]
    exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity)⟩
  have he (n : ℕ) : (σ^n)⁻¹ = t^(-(n:ℝ)/2) := by
    rw [show σ=√t from h,sqrt_eq_rpow,← rpow_mul_natCast ht.le,
      ← rpow_neg ht.le,show -(1/2*n:ℝ) = -(n:ℝ)/2 by ring]
  have h4 := he 4
  rw [show -(↑(4:ℕ):ℝ)/2 = -2 by norm_num] at h4
  rw [h4,he u]
  exact ⟨le_add_of_nonneg_left zero_le_one,le_add_of_nonneg_left zero_le_one⟩

end UV.MarkedRoot
