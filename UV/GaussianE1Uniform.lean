import UV.GaussianE1Representation

/-! Compact-set majorants and genuine uniform convergence of the principal-E1
parameter integral as the x endpoints are restored. -/

noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped Topology

namespace UV

theorem gaussian_remainder_inner_bound {t m x : ℝ} (ht : 0 ≤ t)
    (hx : x ∈ Ioo (0 : ℝ) 1) {z : ℂ} {R : ℝ} (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖∫ v in Ioo (0 : ℝ) 1, gaussianRemainderUnitIntegrand t m z (x, v)‖ ≤
      t * R * Real.exp (t * R) := by
  have hA := gaussian_remainder_scale_bounds ht hx
  have hb := norm_integral_le_of_norm_le
    (integrable_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (t * R * Real.exp (t * R)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      have h₀ := gaussian_remainder_unit_bound (m := m) (p := (x, v)) ht z hx hv
      exact h₀.trans (mul_le_mul
        (mul_le_mul hA.2.2 hz (norm_nonneg _) ht)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht))
        (Real.exp_nonneg _) (mul_nonneg ht hR)))
  simpa using hb

theorem gaussian_E1_compact_majorant {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ bubbleCutDomain m) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioo (0 : ℝ) 1) ∧
      (∀ x, 0 ≤ M x) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K,
        ‖complexExponentialIntegral (gaussianE1Argument t m z x)‖ ≤ M x := by
  obtain ⟨B, hB⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn
    (standardBubbleLog_continuousOn hm hsub)
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let R : ℝ := max 0 R₀
  have hR : 0 ≤ R := le_max_left _ _
  have hzero : IntegrableOn (fun x => |exponentialIntegral (gaussianWmin t x * m ^ 2)|)
      (Ioo (0 : ℝ) 1) := by
    simpa only [mul_zero, add_zero] using
      (gaussian_E1_euclidean_integrable ht hm (show (0 : ℝ) ≤ 0 from le_rfl)).abs
  refine ⟨fun x => |exponentialIntegral (gaussianWmin t x * m ^ 2)| + max 0 B +
      t * R * Real.exp (t * R), (hzero.add (integrable_const _)).add (integrable_const _),
      fun x => by positivity, ?_⟩
  intro x hx z hz
  rw [gaussian_E1_pointwise ht hm hx (hsub hz)]
  have hzR : ‖z‖ ≤ R := (hR₀ z hz).trans (le_max_right _ _)
  have hL : ‖standardBubbleLog m z x‖ ≤ max 0 B :=
    (hB (z, x) ⟨hz, hx.1.le, hx.2.le⟩).trans (le_max_right _ _)
  calc
    _ ≤ ‖(exponentialIntegral (gaussianWmin t x * m ^ 2) : ℂ)‖ +
        ‖standardBubbleLog m z x‖ +
          ‖∫ v in Ioo (0 : ℝ) 1, gaussianRemainderUnitIntegrand t m z (x, v)‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (add_le_add_left hL _)
        (gaussian_remainder_inner_bound ht.le hx hR hzR)

def gaussianEndpointCutoff (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem gaussianEndpointCutoff_pos (n : ℕ) : 0 < gaussianEndpointCutoff n := by
  unfold gaussianEndpointCutoff
  positivity

theorem gaussianEndpointCutoff_tendsto :
    Tendsto gaussianEndpointCutoff atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- An integrable common majorant gives uniform recovery of the full interval
from the actual endpoint-truncated Bochner integrals. -/
theorem uniform_endpoint_integrals {Z : Type*} {F : Z → ℝ → ℂ} {K : Set Z}
    {M : ℝ → ℝ} (hM : IntegrableOn M (Ioo (0 : ℝ) 1)) (hM0 : ∀ x, 0 ≤ M x)
    (hi : ∀ z ∈ K, IntegrableOn (F z) (Ioo (0 : ℝ) 1))
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K, ‖F z x‖ ≤ M x) :
    TendstoUniformlyOn (fun n z => ∫ x in Icc (gaussianEndpointCutoff n)
      (1 - gaussianEndpointCutoff n), F z x)
      (fun z => ∫ x in Ioo (0 : ℝ) 1, F z x) atTop K := by
  let S := fun n => Icc (gaussianEndpointCutoff n) (1 - gaussianEndpointCutoff n)
  let σ := volume.restrict (Ioo (0 : ℝ) 1)
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_Icc
  have hSsub (n : ℕ) : S n ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    have hn := gaussianEndpointCutoff_pos n
    exact ⟨hn.trans_le hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
  let T := fun n => (S n)ᶜ.indicator M
  have hlim : Tendsto (fun n => ∫ x, T n x ∂σ) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_of_dominated_convergence (μ := σ) (F := T) (f := fun _ => (0 : ℝ)) M
      (fun n => hM.aestronglyMeasurable.indicator (hS n).compl)
      hM
      (fun n => Eventually.of_forall (fun x => by
        dsimp [T]
        by_cases hx : x ∈ (S n)ᶜ
        · simp only [indicator_of_mem hx, abs_of_nonneg (hM0 x), le_refl]
        · simpa only [indicator_of_notMem hx, abs_zero] using hM0 x))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [gaussianEndpointCutoff_tendsto.eventually (gt_mem_nhds hx.1),
          gaussianEndpointCutoff_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n hn₁ hn₂
        have hxn : x ∈ S n := ⟨hn₁.le, by linarith⟩
        simp [T, hxn])
    simpa only [integral_zero] using h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  have hsplit := integral_add_compl (μ := σ) (hS n) (hi z hz)
  have htrunc : (∫ x in S n, F z x ∂σ) = ∫ x in S n, F z x := by
    dsimp only [σ]
    rw [Measure.restrict_restrict (hS n), inter_eq_left.mpr (hSsub n)]
  have he : (∫ x in S n, F z x) - (∫ x, F z x ∂σ) =
      -(∫ x in (S n)ᶜ, F z x ∂σ) := by
    rw [← htrunc, ← hsplit]
    abel
  change dist (∫ x, F z x ∂σ) (∫ x in S n, F z x) < ε
  rw [dist_comm, dist_eq_norm, he, norm_neg]
  apply lt_of_le_of_lt _ hn
  have hb' : ∀ᵐ x ∂σ.restrict (S n)ᶜ, ‖F z x‖ ≤ M x := by
    apply ae_restrict_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hb x hx z hz
  have hh := norm_integral_le_of_norm_le hM.integrableOn hb'
  simpa only [T, integral_indicator (hS n).compl] using hh

/-- Locally uniform convergence in the literal x-integral of eq:gaussian-E1. -/
theorem gaussian_E1_locally_uniform {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ bubbleCutDomain m) :
    TendstoUniformlyOn (fun n z => ∫ x in Icc (gaussianEndpointCutoff n)
      (1 - gaussianEndpointCutoff n), complexExponentialIntegral (gaussianE1Argument t m z x))
      (fun z => ∫ x in Ioo (0 : ℝ) 1,
        complexExponentialIntegral (gaussianE1Argument t m z x)) atTop K := by
  obtain ⟨M, hM, hM0, hb⟩ := gaussian_E1_compact_majorant ht hm hK hsub
  exact uniform_endpoint_integrals hM hM0 (fun z hz => gaussian_E1_integrable ht hm (hsub hz)) hb

end UV
