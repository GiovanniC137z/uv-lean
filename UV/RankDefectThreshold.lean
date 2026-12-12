import UV.RankDefectBasis

/-! Positive threshold interaction on the original pair space. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
namespace UV.SectorPlane.PairThreshold
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure ℝ} {s₀ : ℝ}

def perturbation (φ v : Pair μ H) : Pair μ H →L[ℂ] Pair μ H :=
  (innerSL ℂ v).smulRight ((inner ℂ φ v)⁻¹ • v)

theorem perturbation_apply (φ v x : Pair μ H) :
    perturbation φ v x = (inner ℂ v x / inner ℂ φ v) • v := by
  change inner ℂ v x • ((inner ℂ φ v)⁻¹ • v) = _
  rw [smul_smul,div_eq_mul_inv]

theorem threshold_eigen {φ v : Pair μ H} (hv : Acts (fun s => s-s₀) φ v)
    (hs : ∀ᵐ s ∂μ, s₀ < s) (hp : φ ≠ 0) :
    perturbation φ v φ = v ∧ v ≠ 0 := by
  have hpos := acts_positive hv (hs.mono fun _ h => sub_pos.mpr h) hp
  have hd : inner ℂ φ v ≠ 0 := by intro he; simp [he] at hpos
  refine ⟨?_,by intro he; simp [he] at hd⟩
  rw [perturbation_apply,← acts_symmetric hv hv,div_self hd,one_smul]

theorem rank_one_range {φ v : Pair μ H} (hv : Acts (fun s => s-s₀) φ v)
    (hs : ∀ᵐ s ∂μ, s₀ < s) (hp : φ ≠ 0) :
    Set.range (perturbation φ v) = Set.range (fun c : ℂ => c • v) ∧ v ≠ 0 := by
  obtain ⟨he,hne⟩ := threshold_eigen hv hs hp
  refine ⟨Set.ext fun x => ⟨?_,?_⟩,hne⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(perturbation_apply φ v y).symm⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c • φ, by rw [map_smul,he]⟩

/-- In the graph-domain formulation y=Yx, v=Yφ, the corrected operator
is T_c x = s₀ x + y − perturbation φ v x. The excess energy is strictly
positive away from the one-dimensional threshold space. -/
theorem corrected_threshold {φ v x y : Pair μ H} (hv : Acts (fun s => s-s₀) φ v)
    (hy : Acts (fun s => s-s₀) x y) (hs : ∀ᵐ s ∂μ, s₀ < s) (hp : φ ≠ 0) :
    let Tc := (s₀:ℂ) • x + y - perturbation φ v x
    s₀ * ‖x‖^2 ≤ (inner ℂ x Tc).re ∧
    ((inner ℂ x Tc).re = s₀ * ‖x‖^2 ↔ ∃ c : ℂ, x = c • φ) := by
  intro Tc
  have hw : ∀ᵐ s ∂μ, 0 < s-s₀ := hs.mono fun _ h => sub_pos.mpr h
  have hpos := acts_positive hv hw hp
  have hd : inner ℂ φ v ≠ 0 := by intro he; simp [he] at hpos
  let c := inner ℂ v x / inner ℂ φ v
  have ho : inner ℂ φ (y-c • v) = 0 := by
    rw [inner_sub_right,inner_smul_right,acts_symmetric hy hv,div_mul_cancel₀ _ hd,sub_self]
  have he : (inner ℂ x Tc).re =
      s₀*‖x‖^2 + (inner ℂ (x-c • φ) (y-c • v)).re := by
    unfold Tc
    rw [perturbation_apply,add_sub_assoc]
    change (inner ℂ x ((s₀:ℂ) • x + (y-c • v))).re = _
    rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      inner_sub_left,inner_smul_left,ho,mul_zero, sub_zero]
    simp [pow_two]
  rw [he]
  by_cases hz : x-c • φ = 0
  · rw [hz,inner_zero_left,Complex.zero_re,add_zero]
    exact ⟨le_rfl,iff_of_true rfl ⟨c,sub_eq_zero.mp hz⟩⟩
  have hq := acts_positive (acts_residual hy hv c) hw hz
  refine ⟨le_add_of_nonneg_right hq.le,iff_of_false (ne_of_gt (lt_add_of_pos_right _ hq)) ?_⟩
  rintro ⟨d,hx⟩
  have hc : c = d := by
    unfold c
    rw [hx,inner_smul_right,← acts_symmetric hv hv,mul_div_cancel_right₀ _ hd]
  exact hz (by rw [hc,←hx,sub_self])

end UV.SectorPlane.PairThreshold
