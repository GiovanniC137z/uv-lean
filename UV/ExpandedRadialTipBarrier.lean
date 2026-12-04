import UV.ExpandedRadialOperatorPositive
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Inhomogeneous r^8 comparison at the singular endpoint of the actual
quartic radial differential expression. This estimates solutions from
their forcing and outer value; the endpoint estimate is not a premise. -/

noncomputable section
open Set Real
open scoped NNReal

namespace UV.ExpandedRadialTipBarrier

open UV.CollarEigenmode
open UV.ExpandedRadialOperator (scalar_barrier_principle)

theorem power_eight_hasDerivAt (A r : ℝ) :
    HasDerivAt (fun x : ℝ => A * x ^ 8) (8 * A * r ^ 7) r := by
  convert ((hasDerivAt_id r).pow 8).const_mul A using 1
  simp only [id_eq]
  ring

theorem power_seven_hasDerivAt (A r : ℝ) :
    HasDerivAt (fun x : ℝ => 8 * A * x ^ 7) (56 * A * r ^ 6) r := by
  convert ((hasDerivAt_id r).pow 7).const_mul (8 * A) using 1
  simp only [id_eq]
  ring

theorem power_eight_expression (A c r : ℝ) (hr : r ≠ 0) :
    potential (3 * c) r * (A * r ^ 8) - 56 * A * r ^ 6 =
      A * (9 * c ^ 2 - 54 * r ^ 6) := by
  unfold potential
  field_simp
  ring

theorem inhomogeneous_power_eight_bound
    (u g f : ℝ → ℝ) (c A M h : ℝ)
    (hA : 0 ≤ A) (hC : ContinuousOn u (Icc 0 h)) (h0 : u 0 = 0)
    (houter : |u h| ≤ A * h ^ 8)
    (hforce : ∀ r ∈ Ioo 0 h, |f r| ≤ M)
    (hmargin : M ≤ A * (9 * c ^ 2 - 54 * h ^ 6))
    (hdu : ∀ r ∈ Ioo 0 h, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo 0 h,
      HasDerivAt g (potential (3 * c) r * u r - f r) r) :
    ∀ r ∈ Icc 0 h, |u r| ≤ A * r ^ 8 := by
  have hV (r : ℝ) (hr : r ∈ Ioo 0 h) : 0 < potential (3 * c) r := by
    have hr0 := hr.1
    unfold potential
    positivity
  have hcost (r : ℝ) (hr : r ∈ Ioo 0 h) :
      M ≤ A * (9 * c ^ 2 - 54 * r ^ 6) := by
    have hp := pow_le_pow_left₀ hr.1.le hr.2.le 6
    have hm := mul_nonneg hA (sub_nonneg.mpr hp)
    nlinarith
  have hupper := UV.ExpandedRadialOperator.scalar_barrier_principle
    (fun r => A * r ^ 8 - u r) (fun r => 8 * A * r ^ 7 - g r)
    (((continuous_const.mul (continuous_id.pow 8)).continuousOn).sub hC)
    (by simp [h0]) (sub_nonneg.mpr ((abs_le.mp houter).2))
    (fun r hr => (power_eight_hasDerivAt A r).sub (hdu r hr))
    (fun r hr hnegative => by
      refine ⟨56 * A * r ^ 6 - (potential (3 * c) r * u r - f r), ?_,
        (power_seven_hasDerivAt A r).sub (hdg r hr)⟩
      have hi := power_eight_expression A c r (ne_of_gt hr.1)
      have hf := (abs_le.mp (hforce r hr)).2
      have hc := hcost r hr
      have hv := mul_neg_of_pos_of_neg (hV r hr) hnegative
      nlinarith)
  have hlower := UV.ExpandedRadialOperator.scalar_barrier_principle
    (fun r => A * r ^ 8 + u r) (fun r => 8 * A * r ^ 7 + g r)
    (((continuous_const.mul (continuous_id.pow 8)).continuousOn).add hC)
    (by simp [h0]) (by linarith [(abs_le.mp houter).1])
    (fun r hr => (power_eight_hasDerivAt A r).add (hdu r hr))
    (fun r hr hnegative => by
      refine ⟨56 * A * r ^ 6 + (potential (3 * c) r * u r - f r), ?_,
        (power_seven_hasDerivAt A r).add (hdg r hr)⟩
      have hi := power_eight_expression A c r (ne_of_gt hr.1)
      have hf := (abs_le.mp (hforce r hr)).1
      have hc := hcost r hr
      have hv := mul_neg_of_pos_of_neg (hV r hr) hnegative
      nlinarith)
  intro r hr
  apply abs_le.mpr
  constructor
  · linarith [hlower r hr]
  · linarith [hupper r hr]

/-- Continuous forcing and the actual differential equation imply an
`r^8` bound near the singular endpoint.  Neither a boundary rate nor a
choice of a supersolution constant is assumed. -/
theorem exists_inhomogeneous_power_eight_bound
    (u g f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hC : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0)
    (hf : ContinuousOn f (Icc 0 1))
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo 0 1,
      HasDerivAt g (potential (3 * c) r * u r - f r) r) :
    ∃ h ∈ Ioo (0 : ℝ) 1, ∃ A : ℝ, 0 < A ∧
      ∀ r ∈ Icc 0 h, |u r| ≤ A * r ^ 8 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let h : ℝ := min (1 / 2) (c / 4)
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have hh1 : h < 1 := (min_le_left (1 / 2) (c / 4)).trans_lt (by norm_num)
  have hhC : h ≤ c / 4 := min_le_right _ _
  have hh2 : h ^ 2 ≤ (c / 4) ^ 2 :=
    (sq_le_sq₀ hh.le (by positivity)).mpr hhC
  have hh6 : h ^ 6 ≤ h ^ 2 := by
    calc
      h ^ 6 = h ^ 2 * h ^ 4 := by ring
      _ ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ hh.le hh1.le) (sq_nonneg h)
      _ = h ^ 2 := mul_one _
  let D : ℝ := 9 * c ^ 2 - 54 * h ^ 6
  have hD : 0 < D := by
    dsimp [D]
    nlinarith [sq_pos_of_pos hc]
  let A : ℝ := max 0 (max (|u h| / h ^ 8) (M / D)) + 1
  have hA : 0 < A := by
    dsimp [A]
    linarith [le_max_left 0 (max (|u h| / h ^ 8) (M / D))]
  have hAM : M / D ≤ A := by
    dsimp [A]
    linarith [le_max_right (|u h| / h ^ 8) (M / D),
      le_max_right 0 (max (|u h| / h ^ 8) (M / D))]
  have hAu : |u h| / h ^ 8 ≤ A := by
    dsimp [A]
    linarith [le_max_left (|u h| / h ^ 8) (M / D),
      le_max_right 0 (max (|u h| / h ^ 8) (M / D))]
  refine ⟨h, ⟨hh, hh1⟩, A, hA,
    inhomogeneous_power_eight_bound u g f c A M h hA.le
      (hC.mono fun _ hr => ⟨hr.1, hr.2.trans hh1.le⟩) h0
      ((div_le_iff₀ (pow_pos hh 8)).mp hAu) ?_
      ((div_le_iff₀ hD).mp hAM) ?_ ?_⟩
  · intro r hr
    simpa only [Real.norm_eq_abs] using hM r ⟨hr.1.le, hr.2.le.trans hh1.le⟩
  · exact fun r hr => hdu r ⟨hr.1, hr.2.trans hh1⟩
  · exact fun r hr => hdg r ⟨hr.1, hr.2.trans hh1⟩

theorem potential_power_eight (A c r : ℝ) (hr : r ≠ 0) :
    potential (3 * c) r * (A * r ^ 8) = A * (2 * r ^ 6 + 9 * c ^ 2) := by
  unfold potential
  field_simp
  ring

/-- The derived `r^8` estimate cancels the entire singular coefficient
in the inhomogeneous differential equation. -/
theorem inhomogeneous_second_derivative_bound
    (u f : ℝ → ℝ) (c A M h : ℝ) (hA : 0 ≤ A) (hh : h ≤ 1)
    (hu : ∀ r ∈ Icc 0 h, |u r| ≤ A * r ^ 8)
    (hf : ∀ r ∈ Ioo 0 h, |f r| ≤ M) :
    ∀ r ∈ Ioo 0 h,
      |potential (3 * c) r * u r - f r| ≤ A * (2 + 9 * c ^ 2) + M := by
  intro r hr
  have hV : 0 ≤ potential (3 * c) r := by
    unfold potential
    positivity
  have hp : r ^ 6 ≤ 1 := pow_le_one₀ hr.1.le (hr.2.le.trans hh)
  calc
    |potential (3 * c) r * u r - f r| ≤
        |potential (3 * c) r * u r| + |f r| := abs_sub _ _
    _ = potential (3 * c) r * |u r| + |f r| := by rw [abs_mul, abs_of_nonneg hV]
    _ ≤ potential (3 * c) r * (A * r ^ 8) + M :=
      add_le_add (mul_le_mul_of_nonneg_left (hu r ⟨hr.1.le, hr.2.le⟩) hV) (hf r hr)
    _ = A * (2 * r ^ 6 + 9 * c ^ 2) + M := by
      rw [potential_power_eight A c r (ne_of_gt hr.1)]
    _ ≤ A * (2 + 9 * c ^ 2) + M := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hp)]

theorem potential_continuousOn_away (c a : ℝ) (ha : 0 < a) :
    ContinuousOn (potential (3 * c)) (Icc a 1) := by
  have hn (r : ℝ) (hr : r ∈ Icc a 1) : r ≠ 0 := ne_of_gt (ha.trans_le hr.1)
  exact (continuousOn_const.div (continuousOn_id.pow 2)
    (fun r hr => pow_ne_zero 2 (hn r hr))).add
    (continuousOn_const.div (continuousOn_id.pow 8)
      (fun r hr => pow_ne_zero 8 (hn r hr)))

theorem exists_bounded_inhomogeneous_second_derivative
    (u g f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hC : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0)
    (hf : ContinuousOn f (Icc 0 1))
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo 0 1,
      HasDerivAt g (potential (3 * c) r * u r - f r) r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ioo 0 1,
      |potential (3 * c) r * u r - f r| ≤ C := by
  obtain ⟨h, hh, A, hA, hu⟩ :=
    exists_inhomogeneous_power_eight_bound u g f hc hC h0 hf hdu hdg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hsub : Icc h 1 ⊆ Icc (0 : ℝ) 1 := fun _ hr => ⟨hh.1.le.trans hr.1, hr.2⟩
  have hw := ((potential_continuousOn_away c h hh.1).mul (hC.mono hsub)).sub
    (hf.mono hsub)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let T := A * (2 + 9 * c ^ 2) + M
  have hT := inhomogeneous_second_derivative_bound u f c A M h hA.le hh.2.le hu
    (fun r hr => by
      simpa only [Real.norm_eq_abs] using (hM r ⟨hr.1.le, hr.2.le.trans hh.2.le⟩))
  refine ⟨max 0 (max T B), le_max_left _ _, fun r hr => ?_⟩
  by_cases hrh : r < h
  · exact (hT r ⟨hr.1, hrh⟩).trans
      ((le_max_left T B).trans (le_max_right 0 (max T B)))
  · have hb : |potential (3 * c) r * u r - f r| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB r ⟨le_of_not_gt hrh, hr.2.le⟩
    exact hb.trans ((le_max_right T B).trans (le_max_right 0 (max T B)))

/-- The classical first derivative extends to a globally Lipschitz
function; no endpoint derivative or endpoint derivative bound is a
premise. -/
theorem exists_lipschitz_gradient_extension
    (u g f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hC : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0)
    (hf : ContinuousOn f (Icc 0 1))
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo 0 1,
      HasDerivAt g (potential (3 * c) r * u r - f r) r) :
    ∃ K : ℝ≥0, ∃ G : ℝ → ℝ, LipschitzWith K G ∧ EqOn g G (Ioo 0 1) := by
  obtain ⟨C, hC0, hbound⟩ :=
    exists_bounded_inhomogeneous_second_derivative u g f hc hC h0 hf hdu hdg
  have hLip : LipschitzOnWith ⟨C, hC0⟩ g (Ioo (0 : ℝ) 1) := by
    apply (convex_Ioo (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun r hr => (hdg r hr).hasDerivWithinAt)
    intro r hr
    exact_mod_cast (show ‖potential (3 * c) r * u r - f r‖ ≤ C by
      simpa only [Real.norm_eq_abs] using hbound r hr)
  obtain ⟨G, hG, heq⟩ := hLip.extend_real
  exact ⟨⟨C, hC0⟩, G, hG, heq⟩

/-- One uniform constant controls the gradient and linear vanishing at
both Dirichlet endpoints. This is the cutoff-energy input derived from
continuous forcing, rather than a boundary regularity hypothesis. -/
theorem exists_endpoint_linear_bound
    (u g f : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hC : ContinuousOn u (Icc 0 1)) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (hf : ContinuousOn f (Icc 0 1))
    (hdu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hdg : ∀ r ∈ Ioo 0 1,
      HasDerivAt g (potential (3 * c) r * u r - f r) r) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ r ∈ Ioo 0 1, |g r| ≤ M) ∧
      (∀ r ∈ Ioo 0 1, |u r| ≤ M * r) ∧
      (∀ r ∈ Ioo 0 1, |u r| ≤ M * (1 - r)) := by
  obtain ⟨K, G, hG, heq⟩ :=
    exists_lipschitz_gradient_extension u g f hc hC h0 hf hdu hdg
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuous.continuousOn : ContinuousOn G (Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := (norm_nonneg (G 0)).trans (hM 0 (by norm_num))
  have hg (r : ℝ) (hr : r ∈ Ioo 0 1) : |g r| ≤ M := by
    rw [heq hr]
    simpa only [Real.norm_eq_abs] using hM r ⟨hr.1.le, hr.2.le⟩
  refine ⟨M, hM0, hg, ?_, ?_⟩
  · intro r hr
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope u g hr.1
      (hC.mono fun y hy => ⟨hy.1, hy.2.trans hr.2.le⟩)
      (fun y hy => hdu y ⟨hy.1, hy.2.trans hr.2⟩)
    have he : g x * r = u r := by
      simp only [h0, sub_zero] at hslope
      exact (eq_div_iff (ne_of_gt hr.1)).mp hslope
    calc
      |u r| = |g x| * r := by rw [← he, abs_mul, abs_of_pos hr.1]
      _ ≤ M * r := mul_le_mul_of_nonneg_right (hg x ⟨hx.1, hx.2.trans hr.2⟩) hr.1.le
  · intro r hr
    obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope u g hr.2
      (hC.mono fun y hy => ⟨hr.1.le.trans hy.1, hy.2⟩)
      (fun y hy => hdu y ⟨hr.1.trans hy.1, hy.2⟩)
    have he : g x * (1 - r) = -u r := by
      simpa only [h1, zero_sub] using (eq_div_iff (ne_of_gt (sub_pos.mpr hr.2))).mp hslope
    calc
      |u r| = |-u r| := (abs_neg _).symm
      _ = |g x| * (1 - r) := by rw [← he, abs_mul, abs_of_pos (sub_pos.mpr hr.2)]
      _ ≤ M * (1 - r) := mul_le_mul_of_nonneg_right
        (hg x ⟨hr.1.trans hx.1, hx.2⟩) (sub_nonneg.mpr hr.2.le)

end UV.ExpandedRadialTipBarrier
