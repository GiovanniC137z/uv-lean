import UV.ZeroKuboProduct

/-! Removing the projections for a fixed physical test. No assumption on the one-point function. The normalization and both moments are taken through the same limit. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : Type*} {l : Filter α} [l.IsCountablyGenerated] [l.NeBot]

omit [l.IsCountablyGenerated] in
theorem between_limit {δ : ℝ} {M v : α → ℝ} {b c : ℝ}
    (hb : Tendsto M l (𝓝 b)) (hc : Tendsto v l (𝓝 c))
    (h : ∀ᶠ i in l,Between δ (M i) (v i)) : Between δ b c :=
  ⟨le_of_tendsto_of_tendsto (hb.div_const _) hc (h.mono fun _ hi => hi.1),
    fun hd => le_of_tendsto_of_tendsto hc (hb.div_const _) (h.mono fun _ hi => hi.2 hd)⟩

omit [IsProbabilityMeasure μ] [l.NeBot] in
theorem weight_limit {W : α → Ω → ℝ} {w Y : Ω → ℝ}
    (hy : ∀ j : ℕ,j≤2 → Integrable (fun x => Y x^j) μ)
    {C : ℝ} (hw : ∀ i,AEStronglyMeasurable (W i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖W i x‖≤C) (hp : (∫ x,w x ∂μ)≠0)
    (he : ∀ᵐ x ∂μ,Tendsto (fun i => W i x) l (𝓝 (w x))) :
    Tendsto (fun i => variance μ (W i) Y) l (𝓝 (variance μ w Y)) := by
  have h (j : ℕ) (hj : j≤2) :
      Tendsto (fun i => testMoment μ (W i) Y j) l (𝓝 (testMoment μ w Y j)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖Y x ^ j‖*C)
      (Eventually.of_forall fun i => (hy j hj).aestronglyMeasurable.mul (hw i))
      _ ((hy j hj).norm.mul_const C)
    · exact he.mono fun x hx => tendsto_const_nhds.mul hx
    exact Eventually.of_forall fun i => (hb i).mono fun x hx =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hz : testMoment μ w Y 0≠0 := by rwa [test_at_zero]
  exact ((h 2 le_rfl).div (h 0 (by decide)) hz).sub
    (((h 1 (by decide)).div (h 0 (by decide)) hz).pow 2)

theorem normed_weight {w : Ω → ℝ} (hi : Integrable w μ) (hp : ∀ᵐ x ∂μ, 1 ≤ w x) :
    (∫ x,w x ∂μ) ≠ 0 := by
  have h := integral_mono_ae (integrable_const 1) hi hp
  exact ne_of_gt ((show (0:ℝ)<∫ _ : Ω,(1:ℝ) ∂μ by simp).trans_le h)

end UV.SlabPhoton
