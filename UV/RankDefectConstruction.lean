import UV.RankDefectStrength

/-! Construction of the threshold interaction from the pair row with finite
second moment. No boundedness of multiplication by s is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace UV.SectorPlane.PairThreshold
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : Measure ℝ}
  {s₀ : ℝ} {u : Pair μ H}

theorem acts_of_second {w : ℝ → ℝ} (hw : Measurable w)
    (hi : Integrable (fun s : ℝ => s^2 * ‖u s‖^2) μ)
    (hb : ∀ᵐ s ∂μ, (w s)^2 ≤ 1+s^2) : ∃ v : Pair μ H, Acts w u v := by
  let f := fun s : ℝ => (w s:ℂ) • u s
  have hm : AEStronglyMeasurable f μ :=
    (Complex.measurable_ofReal.comp hw).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    have hn := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    refine (hn.add hi).mono' (hm.norm.pow 2) ?_
    filter_upwards [hb] with s h
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [f,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,mul_pow,sq_abs,Pi.add_apply]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg ‖u s‖)).trans_eq (by ring)
  exact ⟨hf.toLp _,hf.coeFn_toLp⟩

theorem threshold_rows (h₀ : 0 ≤ s₀) (hs : ∀ᵐ s ∂μ, s₀ < s)
    (hi : Integrable (fun s : ℝ => s^2 * ‖u s‖^2) μ) :
    ∃ v j : Pair μ H, Acts (fun s => s-s₀) (normalized u) v ∧ Acts Real.sqrt u j := by
  obtain ⟨w,hw⟩ := acts_of_second (w:=fun s => s-s₀) (by fun_prop) hi
    (hs.mono fun s h => by nlinarith)
  obtain ⟨j,hj⟩ := acts_of_second Real.continuous_sqrt.measurable hi
    (hs.mono fun s h => by rw [Real.sq_sqrt (h₀.trans h.le)]; nlinarith [sq_nonneg (s-1)])
  let c := (Real.sqrt (moment u 1):ℂ)⁻¹
  refine ⟨c • w,j,?_,hj⟩
  change Acts _ (c • u) _
  unfold Acts
  filter_upwards [hw,Lp.coeFn_smul c w,Lp.coeFn_smul c u] with s h hw' hu'
  rw [hw',hu',Pi.smul_apply,Pi.smul_apply,h,smul_comm]

/-- The threshold eigenstate and its conserved-current overlap, on the same
non-atomic continuum. The graph of Y is encoded by Acts. -/
theorem pair_threshold [NoAtoms μ] (h₀ : 0 ≤ s₀) (hs : ∀ᵐ s ∂μ, s₀ < s)
    (hu : u ≠ 0) (hi : Integrable (fun s : ℝ => s^2 * ‖u s‖^2) μ) :
    let φ := normalized u
    ∃ v j : Pair μ H, Acts (fun s => s-s₀) φ v ∧ Acts Real.sqrt u j ∧
      ‖φ‖ = 1 ∧ (s₀:ℂ) • φ + v - perturbation φ v φ = (s₀:ℂ) • φ ∧
      (∀ x y : Pair μ H, Acts (fun s => s-s₀) x y →
        s₀ * ‖x‖^2 ≤ (inner ℂ x ((s₀:ℂ) • x + y - perturbation φ v x)).re) ∧
      ‖j‖^2 = moment u id ∧
      ‖inner ℂ j φ‖^2 = moment u Real.sqrt ^ 2 / moment u 1 ∧
      0 < moment u Real.sqrt ^ 2 / moment u 1 ∧
      moment u Real.sqrt ^ 2 / moment u 1 < moment u id := by
  intro φ
  obtain ⟨v,j,hv,hj⟩ := threshold_rows h₀ hs hi
  have hsp := hs.mono fun _ h => h₀.trans_lt h
  have hp : φ ≠ 0 := norm_ne_zero_iff.mp ((normalized_unit hu).trans_ne one_ne_zero)
  have he := (threshold_eigen hv hs hp).1
  refine ⟨v,j,hv,hj,normalized_unit hu,?_,fun _ _ hy => (corrected_threshold hv hy hs hp).1,
    current_norm hj hsp,(current_strength hj hsp hu).1,(current_strength hj hsp hu).2,
    strict_strength hj hsp hu⟩
  rw [he,add_sub_cancel_right]

end UV.SectorPlane.PairThreshold
