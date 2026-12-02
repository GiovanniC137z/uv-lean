import UV.LocalPlemelj
import UV.AdditionalCarrierCalculus

/-! A quantitative C1 multiplier theorem for the actual local boundary
integrals. The estimate is uniform in the regulator; mere pointwise
convergence of a numerator is never used as a substitute. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology Interval

namespace UV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem local_dslope_norm_le {R C : ℝ} (hR : 0 < R) {φ : ℝ → E}
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ φ x)
    (hb : ∀ x ∈ Icc (-R) R, ‖deriv φ x‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc (-R) R) : ‖dslope φ 0 x‖ ≤ C := by
  have h0 : (0 : ℝ) ∈ Icc (-R) R := by constructor <;> linarith
  by_cases hxe : x = 0
  · simpa only [hxe, dslope_same] using hb 0 h0
  · rw [dslope_of_ne _ hxe, slope_def_module, sub_zero, norm_smul, norm_inv]
    have hh := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le hd hb h0 hx
    simp only [sub_zero] at hh
    calc
      _ ≤ ‖x‖⁻¹ * (C * ‖x‖) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (norm_nonneg x))
      _ = C := by field_simp

theorem localResolventPair_decomposition [CompleteSpace E] {R η ε : ℝ} (hR : 0 < R)
    (hη : η ≠ 0) (hε : ε ≠ 0) {φ : ℝ → E}
    (hc : ContinuousOn φ (Icc (-R) R)) (hd : DifferentiableAt ℝ φ 0) :
    localResolventPair R η ε φ =
      (∫ x in -R..R, ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x) +
        (∫ x in -R..R, localResolvent η ε x) • φ 0 := by
  have hds := (continuousOn_dslope (Icc_mem_nhds (neg_neg_of_pos hR) hR)).mpr ⟨hc, hd⟩
  have hk := localResolvent_continuous hη hε
  have hi : IntervalIntegrable (fun x : ℝ =>
      ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x) volume (-R) R :=
    ((Complex.continuous_ofReal.mul hk).continuousOn.smul hds).intervalIntegrable_of_Icc
      (by linarith : -R ≤ R)
  unfold localResolventPair
  simp_rw [localResolvent_test_decomposition]
  rw [intervalIntegral.integral_add hi ((hk.smul continuous_const).intervalIntegrable (-R) R),
    intervalIntegral.integral_smul_const]

theorem localResolvent_interval_norm_le {R η ε : ℝ} (hε : 0 < ε) (hη : η ^ 2 = 1) :
    ‖∫ x in -R..R, localResolvent η ε x‖ ≤ Real.pi := by
  rw [localResolvent_interval_integral hε hη, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : |η| = 1 := by
    rcases sq_eq_one_iff.mp hη with h | h <;> simp [h]
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), he, mul_one]
  have ha : |Real.arctan (R / ε)| < Real.pi / 2 :=
    abs_lt.mpr (Real.arctan_mem_Ioo _)
  linarith

theorem localResolventPair_C1_bound [CompleteSpace E] {R η ε C0 C1 : ℝ} (hR : 0 < R)
    (hη : η ^ 2 = 1) (hε : 0 < ε) {φ : ℝ → E}
    (hd : ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ φ x)
    (h0 : ‖φ 0‖ ≤ C0) (h1 : ∀ x ∈ Icc (-R) R, ‖deriv φ x‖ ≤ C1) :
    ‖localResolventPair R η ε φ‖ ≤ 2 * R * C1 + Real.pi * C0 := by
  have hz : (0 : ℝ) ∈ Icc (-R) R := by constructor <;> linarith
  have hηne : η ≠ 0 := by intro hh; simp [hh] at hη
  have hc : ContinuousOn φ (Icc (-R) R) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  rw [localResolventPair_decomposition hR hηne hε.ne' hc (hd 0 hz)]
  have hreg : ‖∫ x in -R..R, ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x‖ ≤
      2 * R * C1 := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -R) (b := R) (C := C1) (f := fun x =>
        ((x : ℂ) * localResolvent η ε x) • dslope φ 0 x) (fun x hx => by
          have hx' : x ∈ Icc (-R) R := by
            rw [uIoc_of_le (by linarith : -R ≤ R)] at hx
            exact ⟨hx.1.le, hx.2⟩
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right (localResolvent_regular_factor_bound η ε x)
            (norm_nonneg _)).trans ((one_mul _).le.trans (local_dslope_norm_le hR hd h1 hx')))
    simpa only [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * R), mul_comm C1] using hh
  have hdelta : ‖(∫ x in -R..R, localResolvent η ε x) • φ 0‖ ≤ Real.pi * C0 := by
    rw [norm_smul]
    exact mul_le_mul (localResolvent_interval_norm_le hε hη) h0 (norm_nonneg _) Real.pi_pos.le
  exact (norm_add_le _ _).trans (add_le_add hreg hdelta)

theorem localResolvent_C1_error_tendsto_zero [CompleteSpace E] {R η : ℝ} (hR : 0 < R) (hη : η ^ 2 = 1)
    (g : ℝ → ℝ → E) (δ0 δ1 : ℝ → ℝ)
    (hδ0 : Tendsto δ0 (𝓝[>] 0) (𝓝 0)) (hδ1 : Tendsto δ1 (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (g ε) x)
    (h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖g ε 0‖ ≤ δ0 ε)
    (h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-R) R, ‖deriv (g ε) x‖ ≤ δ1 ε) :
    Tendsto (fun ε : ℝ => localResolventPair R η ε (g ε)) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [self_mem_nhdsWithin, hd, h0, h1] with ε hε hdε h0ε h1ε
    exact localResolventPair_C1_bound hR hη hε hdε h0ε h1ε
  · simpa only [mul_zero, add_zero] using
      (hδ1.const_mul (2 * R)).add (hδ0.const_mul Real.pi)

/-- Local C1 convergence of regulated numerator errors is sufficient for
the multiplier passage in the boundary distribution. -/
theorem local_sokhotski_plemelj_C1_multipliers [CompleteSpace E] {R η : ℝ} (hR : 0 < R) (hη : η ^ 2 = 1)
    {φ : ℝ → E} (hc : ContinuousOn φ (Icc (-R) R)) (hdφ : DifferentiableAt ℝ φ 0)
    (g : ℝ → ℝ → E) (δ0 δ1 : ℝ → ℝ)
    (hδ0 : Tendsto δ0 (𝓝[>] 0) (𝓝 0)) (hδ1 : Tendsto δ1 (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-R) R, DifferentiableAt ℝ (g ε) x)
    (h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖g ε 0‖ ≤ δ0 ε)
    (h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (-R) R, ‖deriv (g ε) x‖ ≤ δ1 ε) :
    Tendsto (fun ε : ℝ => localResolventPair R η ε (fun x => φ x + g ε x)) (𝓝[>] 0)
      (𝓝 (localPrincipalValue R φ - (Complex.I * (η * Real.pi : ℝ)) • φ 0)) := by
  have hηne : η ≠ 0 := by intro hh; simp [hh] at hη
  have ht := (local_sokhotski_plemelj hR hη hc hdφ).add
    (localResolvent_C1_error_tendsto_zero hR hη g δ0 δ1 hδ0 hδ1 hd h0 h1)
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hd] with ε hε hdε
  have hk := localResolvent_continuous hηne (ne_of_gt hε)
  have hcε : ContinuousOn (g ε) (Icc (-R) R) :=
    fun x hx => (hdε x hx).continuousAt.continuousWithinAt
  unfold localResolventPair
  simp_rw [smul_add]
  rw [intervalIntegral.integral_add
    ((hk.continuousOn.smul hc).intervalIntegrable_of_Icc (by linarith))
    ((hk.continuousOn.smul hcε).intervalIntegrable_of_Icc (by linarith))]

end UV
