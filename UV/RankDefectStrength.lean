import UV.RankDefectThreshold

/-! The actual conserved-current overlap at the normalized threshold row. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace UV.SectorPlane.PairThreshold
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : Measure ℝ}

def moment (u : Pair μ H) (w : ℝ → ℝ) := ∫ s, w s * ‖u s‖^2 ∂μ

theorem zeroth (u : Pair μ H) : moment u 1 = ‖u‖^2 := by
  have h : Acts 1 u u := .of_forall fun s => by simp
  have he := congrArg Complex.re (acts_inner h).2
  rw [Complex.ofReal_re,inner_self_eq_norm_sq_to_K] at he
  simpa [moment,pow_two] using he.symm

def normalized (u : Pair μ H) := ((Real.sqrt (moment u 1):ℂ)⁻¹) • u

theorem normalized_unit {u : Pair μ H} (hu : u ≠ 0) : ‖normalized u‖ = 1 := by
  rw [normalized,norm_smul,norm_inv, Complex.norm_real, Real.norm_eq_abs,zeroth,
    Real.sqrt_sq (norm_nonneg _),abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem current_norm {u j : Pair μ H} (hj : Acts Real.sqrt u j)
    (hs : ∀ᵐ s ∂μ, 0 < s) : ‖j‖^2 = moment u id := by
  rw [←zeroth]
  unfold moment
  apply integral_congr_ae
  filter_upwards [hj,hs] with s h h'
  rw [h,norm_smul, Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt h'.le,Pi.one_apply,one_mul,id_eq]

theorem current_strength {u j : Pair μ H} (hj : Acts Real.sqrt u j)
    (hs : ∀ᵐ s ∂μ, 0 < s) (hu : u ≠ 0) :
    ‖inner ℂ j (normalized u)‖^2 = moment u Real.sqrt ^ 2 / moment u 1 ∧
    0 < moment u Real.sqrt ^ 2 / moment u 1 := by
  have hp := acts_positive hj (hs.mono fun _ h => Real.sqrt_pos.mpr h) hu
  have he : inner ℂ u j = ((moment u Real.sqrt):ℂ) := (acts_inner hj).2
  rw [he,Complex.ofReal_re] at hp
  have h0 : 0 < moment u 1 := (zeroth u).symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hu)
  refine ⟨?_,by positivity⟩
  rw [normalized,inner_smul_right,← acts_symmetric hj hj,he,norm_mul,norm_inv,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,inv_pow,
    sq_abs,sq_abs,Real.sq_sqrt h0.le,div_eq_mul_inv,mul_comm]

theorem strict_strength [NoAtoms μ] {u j : Pair μ H} (hj : Acts Real.sqrt u j)
    (hs : ∀ᵐ s ∂μ, 0 < s) (hu : u ≠ 0) :
    moment u Real.sqrt ^ 2 / moment u 1 < moment u id := by
  have hp := acts_positive hj (hs.mono fun _ h => Real.sqrt_pos.mpr h) hu
  have hj0 : j ≠ 0 := fun h => by simp [h] at hp
  have hl : ‖inner ℂ u j‖ < ‖u‖ * ‖j‖ := by
    refine (norm_inner_le_norm u j).lt_of_ne ?_
    intro heq
    obtain ⟨c,_,he⟩ := (norm_inner_eq_norm_iff hu hj0).mp heq
    have hn : ∀ᵐ s ∂μ, s ≠ c.re^2 := by
      rw [ae_iff]
      simp
    apply hu
    apply Lp.ext
    filter_upwards [hj,hs,hn,Lp.coeFn_smul c u,Lp.coeFn_zero H 2 μ] with s h h' hne hc hz
    rw [he,hc,Pi.smul_apply] at h
    rw [hz]
    by_contra hu'
    have hsc := smul_left_injective ℂ hu' h
    apply hne
    rw [hsc,Complex.ofReal_re,Real.sq_sqrt h'.le]
  rw [(acts_inner hj).2,Complex.norm_real,Real.norm_eq_abs] at hl
  have hsq := pow_lt_pow_left₀ hl (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs,mul_pow] at hsq
  rw [zeroth,←current_norm hj hs,div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu)),mul_comm]
  exact hsq

end UV.SectorPlane.PairThreshold
