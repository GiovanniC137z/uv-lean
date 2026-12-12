import UV.RankDefectConstruction

/-! Exact orthogonal projection on the square-root kinetic form domain,
including vectors outside the domain of multiplication by s. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace UV.SectorPlane.PairThreshold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : Measure ℝ}
  {s₀ : ℝ} {φ v : Pair μ H}

theorem kinetic_square_root (hv : Acts (fun s => s-s₀) φ v) (hs : ∀ᵐ s ∂μ, s₀ < s) :
    ∃ b : Pair μ H, Acts (fun s => Real.sqrt (s-s₀)) φ b ∧
      Acts (fun s => Real.sqrt (s-s₀)) b v := by
  let f := fun s : ℝ => (Real.sqrt (s-s₀):ℂ) • φ s
  have hm : AEStronglyMeasurable f μ :=
    (show Measurable (fun s : ℝ => (Real.sqrt (s-s₀):ℂ)) by
      fun_prop).aestronglyMeasurable.smul (Lp.aestronglyMeasurable φ)
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    apply (acts_inner hv).1.congr
    filter_upwards [hs] with s h
    dsimp only [f]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr h.le)]
  refine ⟨hf.toLp _,hf.coeFn_toLp,?_⟩
  unfold Acts
  filter_upwards [hs,hv,hf.coeFn_toLp] with s h h' hb
  rw [h',hb]
  dsimp only [f]
  rw [smul_smul,← sq,← Complex.ofReal_pow,Real.sq_sqrt (sub_nonneg.mpr h.le)]

theorem form_projection (hv : Acts (fun s => s-s₀) φ v) (hs : ∀ᵐ s ∂μ, s₀ < s)
    (hp : φ ≠ 0) {b x a : Pair μ H}
    (hb : Acts (fun s => Real.sqrt (s-s₀)) b v)
    (ha : Acts (fun s => Real.sqrt (s-s₀)) x a)
    (hφ : Acts (fun s => Real.sqrt (s-s₀)) φ b) :
    let c := inner ℂ v x / inner ℂ φ v
    inner ℂ b (a-c • b) = 0 ∧
    ‖a‖^2 - (inner ℂ x (perturbation φ v x)).re = ‖a-c • b‖^2 ∧
    (inner ℂ x (perturbation φ v x)).re ≤ ‖a‖^2 := by
  intro c
  have hpos := acts_positive hv (hs.mono fun _ h => sub_pos.mpr h) hp
  have hd : inner ℂ φ v ≠ 0 := by intro he; simp [he] at hpos
  have ho : inner ℂ b (a-c • b) = 0 := by
    rw [inner_sub_right,inner_smul_right,acts_symmetric ha hb,← acts_symmetric hb hφ,
      div_mul_cancel₀ _ hd,sub_self]
  have he : inner ℂ (a-c • b) (a-c • b) =
      inner ℂ a a - inner ℂ x (perturbation φ v x) := by
    rw [inner_sub_left,inner_smul_left,ho,mul_zero,sub_zero,inner_sub_right,
      inner_smul_right,perturbation_apply,inner_smul_right,acts_symmetric hb ha]
  have hh := congrArg Complex.re he
  have hn (q : Pair μ H) : (inner ℂ q q).re = ‖q‖^2 :=
    (norm_sq_eq_re_inner (𝕜:=ℂ) q).symm
  rw [Complex.sub_re,hn,hn] at hh
  exact ⟨ho,hh.symm,sub_nonneg.mp ((sq_nonneg _).trans_eq hh)⟩

theorem form_equality (hv : Acts (fun s => s-s₀) φ v) (hs : ∀ᵐ s ∂μ, s₀ < s)
    (hp : φ ≠ 0) {x a : Pair μ H} (ha : Acts (fun s => Real.sqrt (s-s₀)) x a) :
    (inner ℂ x (perturbation φ v x)).re = ‖a‖^2 ↔ ∃ c : ℂ, x = c • φ := by
  obtain ⟨b,hφ,hb⟩ := kinetic_square_root hv hs
  have he := (form_projection hv hs hp hb ha hφ).2.1
  let c := inner ℂ v x / inner ℂ φ v
  have hr := acts_residual ha hφ c
  have hw := hs.mono fun _ h => Real.sqrt_pos.mpr (sub_pos.mpr h)
  constructor
  · intro h
    refine ⟨c,sub_eq_zero.mp ?_⟩
    by_contra hx
    have hi := acts_positive hr hw hx
    have hz : a-c • b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (he.symm.trans
      (sub_eq_zero.mpr h.symm)))
    simp [hz] at hi
  rintro ⟨d,hd⟩
  have hpos := acts_positive hv (hs.mono fun _ h => sub_pos.mpr h) hp
  have hne : inner ℂ φ v ≠ 0 := by intro h; simp [h] at hpos
  have hc : c = d := by
    unfold c
    rw [hd,inner_smul_right,← acts_symmetric hv hv,mul_div_cancel_right₀ _ hne]
  have hz : a-c • b = 0 := by
    have hr' : Acts (fun s => Real.sqrt (s-s₀)) (0 : Pair μ H) (a-c • b) :=
      (show x-c • φ=0 by rw [hc,←hd,sub_self]) ▸ hr
    apply Lp.ext
    filter_upwards [hr',Lp.coeFn_zero H 2 μ] with s hs' h0
    rw [hs',h0]
    simp
  exact (sub_eq_zero.mp (he.trans (by rw [hz];simp))).symm

end UV.SectorPlane.PairThreshold
