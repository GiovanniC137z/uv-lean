import UV.ContinueWilsonVisitContact

/-! Sharp shared-depth test for the reduced connected one-visit response:
all n photons and the opposite external probes meet the same charged line. -/

noncomputable section
open MeasureTheory Set Real Finset
open scoped ENNReal
open UV.SectorPlane
namespace UV

/-- The lower bound restricts actual lattice momenta and preserves the
external probes. The upper bound includes every original internal momentum. -/
theorem wilson_one_visit_bounds (ρ : Measure ℝ) (n : ℕ) (L : ℝ) {σ : ℝ} (hσ : |σ|=1)
    (j : Fin 4) {pStar : Fin 4 → ℤ} (hstar : pStar j=0) :
    ρ (Icc (1:ℝ) 2) * wilsonSliceBudget L^n ≤ wilsonOneVisitResponse ρ n L σ j pStar ∧
    wilsonOneVisitResponse ρ n L σ j pStar ≤
      (4 * 8^n * ρ (Icc (1:ℝ) 2)) * wilsonVisitBudget L^n := by
  let E := Icc (1:ℝ) 2
  let embed := fun (k : Fin n → OrderedHopWinding) (i : Fin n) => j.insertNth (α := fun _ => ℤ) 0 (k i)
  have hinj : Function.Injective embed := by
    intro k t h
    funext i v
    simpa only [embed,Fin.insertNth_apply_succAbove] using congrFun (congrFun h i) (j.succAbove v)
  have hseg (h : ℝ) (hh : h∈E) : 1 ≤ |σ*h| ∧ |σ*h| ≤ 2 := by
    rw [abs_mul,hσ,one_mul,abs_of_pos (lt_of_lt_of_le zero_lt_one hh.1)]
    exact hh
  have extmark (h : ℝ) : ‖wilsonSegmentMark (pStar j) (σ*h)‖^2 = |σ*h|^2 := by
    simp only [hstar,wilson_segment_zero,Complex.norm_real,Real.norm_eq_abs]
  constructor
  · change _ ≤ ∑' p : Fin n → (Fin 4 → ℤ), _
    apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    rw [wilsonSliceBudget,←wilson_joint_visit_sum,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [mul_comm (ρ _),←setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := ρ) (s := E) measurableSet_Icc] with h hh
    have h₁ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (|σ*h|^2) := by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (hseg h hh).1)
    have h₁' : (1:ℝ≥0∞) ≤ ENNReal.ofReal ((σ*h)^2) := by simpa only [sq_abs] using h₁
    dsimp only [embed]
    rw [extmark]
    simp_rw [wilson_contact_line_perpendicular]
    apply le_trans _ (le_mul_of_one_le_left' h₁)
    exact prod_le_prod' (fun _ _ => le_mul_of_one_le_left' h₁')
  · let A := fun p => wilsonVisitAxisWeight L j p
    have ht : ∑' p, A p ≤ wilsonVisitBudget L :=
      single_le_sum (f := fun j => ∑' p, wilsonVisitAxisWeight L j p) (fun _ _ => zero_le _) (mem_univ j)
    have hbound (p : Fin n → (Fin 4 → ℤ)) :
        (∫⁻ h in E, ENNReal.ofReal (‖wilsonSegmentMark (pStar j) (σ*h)‖^2) *
          ∏ i, wilsonContactLine L j (p i) (σ*h) ∂ρ) ≤ (4*8^n*ρ E) * ∏ i, A (p i) := by
      calc
        _ ≤ ∫⁻ _ in E, 4 * ∏ i, (8 * A (p i)) ∂ρ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := ρ) (s := E) measurableSet_Icc] with h hh
          apply mul_le_mul'
          · rw [extmark,show (4:ℝ≥0∞) = ENNReal.ofReal (2^2) by norm_num]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hseg h hh).2 2)
          · exact prod_le_prod' (fun i _ => wilson_contact_line_bound L j (p i) (hseg h hh).2)
        _ = _ := by rw [setLIntegral_const,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]; ac_rfl
    change (∑' _, _) ≤ _
    apply (ENNReal.tsum_le_tsum hbound).trans
    rw [ENNReal.tsum_mul_left,wilson_joint_visit_sum]
    exact mul_le_mul_left' (pow_le_pow_left' ht n) _

/-- The positive charged trace may be any finite nonzero length measure on
[1,2]. The proof therefore applies to the density u(h)K(h) from the source
whenever its off-diagonal trace representation is available. -/
theorem wilson_one_visit_depth_iff (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hρ : ρ (Icc (1:ℝ) 2) ≠ 0) {n : ℕ} (hn : 0<n) {σ : ℝ} (hσ : |σ|=1)
    (j : Fin 4) {pStar : Fin 4 → ℤ} (hstar : pStar j=0) :
    (∫⁻ L in Ici (0:ℝ), wilsonOneVisitResponse ρ n L σ j pStar ∂μ) < ∞ ↔ μ {0}=0 ∧
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ) < ∞ := by
  let mass := ρ (Icc (1:ℝ) 2)
  have hM : mass < ∞ := measure_lt_top _ _
  have hc : 4*8^n*mass < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top (by norm_num))) hM
  have hb := fun L => wilson_one_visit_bounds ρ n L hσ j hstar
  constructor
  · intro h
    apply (wilson_slice_depth_iff μ hn).mp
    simp_rw [wilson_joint_visit_sum]
    have hlow := lt_of_le_of_lt (lintegral_mono (fun L => (hb L).1)) h
    rw [lintegral_const_mul' _ _ hM.ne] at hlow
    rcases ENNReal.mul_lt_top_iff.mp hlow with h'|h'|h'
    · exact h'.2
    · exact (hρ h').elim
    · change (∫⁻ L in Ici (0:ℝ), wilsonSliceBudget L^n ∂μ) < ∞
      rw [h']; exact ENNReal.zero_lt_top
  · intro h
    have hlim := (wilson_budget_depth_iff μ hn).mpr h
    apply lt_of_le_of_lt (lintegral_mono (fun L => (hb L).2))
    rw [lintegral_const_mul' _ _ hc.ne]
    exact ENNReal.mul_lt_top hc hlim

end UV
