import UV.StableGlobalRim
import UV.LocalPrincipalValue

/-! The full stable-half distributional jump, tested against arbitrary
integrable C1 functions on the real invariant axis. The proof includes the
spacelike region and the branch endpoint, not just a neighborhood of the pole. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval
namespace UV

theorem globalPrincipalValue_eq_symmetric_limit {R : ℝ} (hR : 0 < R)
    {f : ℝ → ℂ} (hc : ContinuousOn f (Icc (-R) R))
    (hd : DifferentiableAt ℝ f 0) :
    Tendsto (fun δ : ℝ => localPVTruncated R δ f +
      ∫ x : ℝ in (Icc (-R) R)ᶜ, (x : ℂ)⁻¹ * f x) (𝓝[>] 0)
      (𝓝 (globalPrincipalValue R f)) := by
  exact (localPrincipalValue_eq_symmetric_limit hR hc hd).add_const _

theorem stableGlobalRegulatedPair_split {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (c : ℝ) {η ε : ℝ} (hη : η ^ 2 = 1) (hε : 0 < ε)
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    stableGlobalRegulatedPair a c η ε ψ = stableLocalRegulatedPair R a c η ε ψ +
      ∫ x : ℝ in (Icc (-R) R)ᶜ, stableGlobalIntegrand a c η ε ψ x := by
  have h := integral_add_compl (s := Icc (-R) R) measurableSet_Icc
    (stableGlobalIntegrand_integrable ha c hη hε hψ)
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)] at h
  simpa only [stableGlobalRegulatedPair, stableLocalRegulatedPair,
    localResolventPair, stableGlobalIntegrand, smul_eq_mul, mul_assoc] using h.symm

theorem stableGlobal_tail_difference {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (c : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    (∫ x : ℝ in (Icc (-R) R)ᶜ, (x : ℂ)⁻¹ * stableGlobalRim a 1 (c + x) * ψ x) -
      (∫ x : ℝ in (Icc (-R) R)ᶜ, (x : ℂ)⁻¹ * stableGlobalRim a (-1) (c + x) * ψ x) =
        (2 * I) * ∫ x : ℝ in (Icc (-R) R)ᶜ,
          (x : ℂ)⁻¹ * ((Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) := by
  rw [← integral_sub (stableGlobalRim_tail_integrable ha hR c 1 hψ)
    (stableGlobalRim_tail_integrable ha hR c (-1) hψ), ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have he := stableGlobalRim_difference a (c + x)
    calc
      _ = (x : ℂ)⁻¹ * (stableGlobalRim a 1 (c + x) -
          stableGlobalRim a (-1) (c + x)) * ψ x := by ring
      _ = _ := by rw [he]; ring)

theorem stable_global_coefficient_jump {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    {ψ : ℝ → ℂ} (hψc : ContDiff ℝ 1 ψ) (hψi : Integrable ψ) :
    Tendsto (fun ε : ℝ => stableGlobalRegulatedPair a c 1 ε ψ -
      stableGlobalRegulatedPair a c (-1) ε ψ) (𝓝[>] 0)
      (𝓝 ((2 * I) * globalPrincipalValue (c / 4)
        (fun x => (Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * Real.sqrt c) : ℂ)) * ψ 0)) := by
  have hR : 0 < c / 4 := by positivity
  have hl := stable_local_coefficient_jump a hc hψc
  have ht := (stableGlobal_tail_tendsto ha hR c (by norm_num : (1 : ℝ)^2 = 1) hψi).sub
    (stableGlobal_tail_tendsto ha hR c (by norm_num : (-1 : ℝ)^2 = 1) hψi)
  rw [stableGlobal_tail_difference ha hR c hψi] at ht
  have hh := hl.add ht
  have he : ((2 * I) * localPrincipalValue (c / 4)
      (fun x => (Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) -
        (2 * Real.pi * I * (Real.cos (a * Real.sqrt c) : ℂ)) * ψ 0) +
      (2 * I) * (∫ x : ℝ in (Icc (-(c / 4)) (c / 4))ᶜ,
        (x : ℂ)⁻¹ * ((Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x)) =
      (2 * I) * globalPrincipalValue (c / 4)
        (fun x => (Real.sin (a * Real.sqrt (c + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * Real.sqrt c) : ℂ)) * ψ 0 := by
    unfold globalPrincipalValue
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [stableGlobalRegulatedPair_split ha hR c (by norm_num : (1 : ℝ)^2 = 1) hε hψi,
    stableGlobalRegulatedPair_split ha hR c (by norm_num : (-1 : ℝ)^2 = 1) hε hψi]
  ring

theorem stable_massive_global_coefficient_jump {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    {ψ : ℝ → ℂ} (hψc : ContDiff ℝ 1 ψ) (hψi : Integrable ψ) :
    Tendsto (fun ε : ℝ => stableGlobalRegulatedPair a (m ^ 2) 1 ε ψ -
      stableGlobalRegulatedPair a (m ^ 2) (-1) ε ψ) (𝓝[>] 0)
      (𝓝 ((2 * I) * globalPrincipalValue (m ^ 2 / 4)
        (fun x => (Real.sin (a * Real.sqrt (m ^ 2 + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * m) : ℂ)) * ψ 0)) := by
  simpa only [Real.sqrt_sq hm.le] using
    stable_global_coefficient_jump ha (sq_pos_of_pos hm) hψc hψi

theorem stable_massive_global_directed_jump {a m : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    {ψ : ℝ → ℂ} (hψc : ContDiff ℝ 1 ψ) (hψi : Integrable ψ) :
    Tendsto (fun ε : ℝ =>
      Carrier.directedEmbedding (stableGlobalRegulatedPair a (m ^ 2) 1 ε ψ) -
      Carrier.directedEmbedding (stableGlobalRegulatedPair a (m ^ 2) (-1) ε ψ)) (𝓝[>] 0)
      (𝓝 (Carrier.directedEmbedding ((2 * I) * globalPrincipalValue (m ^ 2 / 4)
        (fun x => (Real.sin (a * Real.sqrt (m ^ 2 + x)) : ℂ) * ψ x) -
          (2 * Real.pi * I * (Real.cos (a * m) : ℂ)) * ψ 0))) := by
  have h := (directedEmbedding_continuous.tendsto _).comp
    (stable_massive_global_coefficient_jump ha hm hψc hψi)
  simpa only [Function.comp_def, map_sub] using h

end UV
