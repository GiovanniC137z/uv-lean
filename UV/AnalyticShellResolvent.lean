import UV.AnalyticShellBounds

/-! The source C1 multiplier passage is derived for any holomorphic shell
numerator and every C1 test function, using explicit O(epsilon) error bounds. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace UV

theorem analytic_shell_resolvent_boundary {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re})
    {c η : ℝ} (hc : 0 < c) (hη : η ^ 2 = 1)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Tendsto (fun ε : ℝ => localResolventPair (c / 4) η ε
      (fun x => G (shellComplexPoint c η ε x) * ψ x)) (𝓝[>] 0)
      (𝓝 (localPrincipalValue (c / 4) (fun x => G (shellComplexPoint c η 0 x) * ψ x) -
        (I * (η * Real.pi : ℝ)) * (G (c : ℂ) * ψ 0))) := by
  obtain ⟨C0, C1, hC0, hC1, hC⟩ := analytic_shell_C1_bounds hG hc
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(c / 4)) (c / 4)) hψ.continuous.continuousOn
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-(c / 4)) (c / 4)) hψ.continuous_deriv_one.continuousOn
  let b0 := max 0 B0
  let b1 := max 0 B1
  have hb0 : 0 ≤ b0 := le_max_left _ _
  have hb1 : 0 ≤ b1 := le_max_left _ _
  have hψ0 (x : ℝ) (hx : x ∈ Icc (-(c / 4)) (c / 4)) : ‖ψ x‖ ≤ b0 :=
    (hB0 x hx).trans (le_max_right _ _)
  have hψ1 (x : ℝ) (hx : x ∈ Icc (-(c / 4)) (c / 4)) : ‖deriv ψ x‖ ≤ b1 :=
    (hB1 x hx).trans (le_max_right _ _)
  let φ := fun x : ℝ => G (shellComplexPoint c η 0 x) * ψ x
  let g := fun ε x : ℝ =>
    (G (shellComplexPoint c η ε x) - G (shellComplexPoint c η 0 x)) * ψ x
  have hφd (x : ℝ) (hx : x ∈ Icc (-(c / 4)) (c / 4)) : DifferentiableAt ℝ φ x :=
    (analytic_shell_point_hasDerivAt hG hc η 0 hx).differentiableAt.mul (hψ.differentiable_one x)
  have hgd (ε x : ℝ) (hx : x ∈ Icc (-(c / 4)) (c / 4)) :
      HasDerivAt (g ε)
        ((deriv G (shellComplexPoint c η ε x) - deriv G (shellComplexPoint c η 0 x)) * ψ x +
          (G (shellComplexPoint c η ε x) - G (shellComplexPoint c η 0 x)) * deriv ψ x) x :=
    ((analytic_shell_point_hasDerivAt hG hc η ε hx).sub
      (analytic_shell_point_hasDerivAt hG hc η 0 hx)).mul (hψ.differentiable_one x).hasDerivAt
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ c / 4 := by
    filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        (gt_mem_nhds (by positivity : (0 : ℝ) < c / 4))] with ε hε hεc
    exact ⟨hε, hεc.le⟩
  have hzero : (0 : ℝ) ∈ Icc (-(c / 4)) (c / 4) := by constructor <;> linarith
  have hg0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖g ε 0‖ ≤ (C0 * b0) * ε := by
    filter_upwards [hsmall] with ε hε
    dsimp only [g]
    rw [norm_mul]
    have hh := mul_le_mul (hC η ε 0 hη hε.1.le hε.2 hzero).1
      (hψ0 0 hzero) (norm_nonneg _) (mul_nonneg hC0 hε.1.le)
    exact hh.trans_eq (by ring)
  have hg1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-(c / 4)) (c / 4),
      ‖deriv (g ε) x‖ ≤ (C1 * b0 + C0 * b1) * ε := by
    filter_upwards [hsmall] with ε hε
    intro x hx
    rw [(hgd ε x hx).deriv]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have hh1 := mul_le_mul (hC η ε x hη hε.1.le hε.2 hx).2
      (hψ0 x hx) (norm_nonneg _) (mul_nonneg hC1 hε.1.le)
    have hh0 := mul_le_mul (hC η ε x hη hε.1.le hε.2 hx).1
      (hψ1 x hx) (norm_nonneg _) (mul_nonneg hC0 hε.1.le)
    exact (add_le_add hh1 hh0).trans_eq (by ring)
  have htε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := local_sokhotski_plemelj_C1_multipliers
    (by positivity : 0 < c / 4) hη
    (fun x hx => (hφd x hx).continuousAt.continuousWithinAt) (hφd 0 hzero)
    g (fun ε => (C0 * b0) * ε) (fun ε => (C1 * b0 + C0 * b1) * ε)
    (by simpa only [mul_zero] using htε.const_mul (C0 * b0))
    (by simpa only [mul_zero] using htε.const_mul (C1 * b0 + C0 * b1))
    (Eventually.of_forall (fun ε x hx => (hgd ε x hx).differentiableAt)) hg0 hg1
  have hφ0 : φ 0 = G (c : ℂ) * ψ 0 := by simp [φ, shellComplexPoint]
  rw [hφ0, smul_eq_mul] at ht
  convert ht using 1
  funext ε
  congr 1
  funext x
  dsimp [φ, g]
  ring

end UV
