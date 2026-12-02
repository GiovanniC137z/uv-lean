import UV.RemainingSpatialReflection

/-! The spatial heat reflection obstruction requires a positive frequency at
the chosen momentum, not a positive mass. A positive frequency floor is used
only to construct a globally continuous bounded comparison covariance. The
constructed packet is supported where this comparison is exactly the original
covariance, so the final negative integral uses the unchanged massless kernel.
-/

noncomputable section
open MeasureTheory Filter Set Function Metric
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap

namespace UV

def clampedSpatialHeatFrequency (δ m : ℝ) (k : SpatialReflectionMomentum) : ℝ :=
  max δ (spatialHeatFrequency m k)

theorem clampedSpatialHeatFrequency_pos {δ : ℝ} (hδ : 0 < δ)
    (m : ℝ) (k : SpatialReflectionMomentum) : 0 < clampedSpatialHeatFrequency δ m k :=
  hδ.trans_le (le_max_left _ _)

theorem clampedSpatialHeatFrequency_continuous (δ m : ℝ) :
    Continuous (clampedSpatialHeatFrequency δ m) := by
  unfold clampedSpatialHeatFrequency spatialHeatFrequency
  fun_prop

def clampedSpatialHeatCovariance (t δ m : ℝ)
    (k : SpatialReflectionMomentum) (u : ℝ) : ℝ :=
  Real.exp (-t * ‖k‖ ^ 2) * heatTimeCovariance t (clampedSpatialHeatFrequency δ m k) u

theorem clampedSpatialHeatCovariance_eq {δ m : ℝ}
    (k : SpatialReflectionMomentum) (hk : δ ≤ spatialHeatFrequency m k) (t u : ℝ) :
    clampedSpatialHeatCovariance t δ m k u = spatialHeatCovariance t m k u := by
  simp only [clampedSpatialHeatCovariance, clampedSpatialHeatFrequency,
    max_eq_right hk, spatialHeatCovariance]

theorem clampedSpatialHeatTimeIntegrand_bound {t δ : ℝ} (hδ : 0 < δ)
    (m : ℝ) (k : SpatialReflectionMomentum) (u p : ℝ) :
    ‖Real.cos (p * u) * heatTimeWeight t (clampedSpatialHeatFrequency δ m k) p‖ ≤
      heatTimeWeight t δ p := by
  have hw := clampedSpatialHeatFrequency_pos hδ m k
  have hle : δ ≤ clampedSpatialHeatFrequency δ m k := le_max_left _ _
  rw [norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (heatTimeWeight_pos (t := t) (p := p) hw).le]
  calc
    _ ≤ heatTimeWeight t (clampedSpatialHeatFrequency δ m k) p :=
      mul_le_of_le_one_left (heatTimeWeight_pos hw).le (Real.abs_cos_le_one _)
    _ ≤ heatTimeWeight t δ p := by
      unfold heatTimeWeight
      apply div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
      nlinarith

theorem clampedSpatialHeatCovariance_joint_continuous {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (m : ℝ) :
    Continuous (fun z : SpatialReflectionMomentum × ℝ =>
      clampedSpatialHeatCovariance t δ m z.1 z.2) := by
  have hi : Integrable (heatTimeWeight t δ) := by
    simpa only [pow_zero, one_mul] using heatTimeWeight_moment_integrable ht hδ 0
  have hcontinuous : Continuous (fun z : SpatialReflectionMomentum × ℝ =>
      ∫ p : ℝ, Real.cos (p * z.2) * heatTimeWeight t (clampedSpatialHeatFrequency δ m z.1) p) := by
    apply continuous_of_dominated (bound := heatTimeWeight t δ)
    · intro z
      exact ((by fun_prop : Continuous (fun p : ℝ => Real.cos (p * z.2))).mul
        (heatTimeWeight_continuous t (clampedSpatialHeatFrequency_pos hδ m z.1))).aestronglyMeasurable
    · intro z
      exact Eventually.of_forall (clampedSpatialHeatTimeIntegrand_bound hδ m z.1 z.2)
    · exact hi
    · filter_upwards with p
      have hω : Continuous (fun z : SpatialReflectionMomentum × ℝ =>
          clampedSpatialHeatFrequency δ m z.1) :=
        (clampedSpatialHeatFrequency_continuous δ m).comp continuous_fst
      have hden : ∀ z : SpatialReflectionMomentum × ℝ,
          p ^ 2 + clampedSpatialHeatFrequency δ m z.1 ^ 2 ≠ 0 := by
        intro z
        have hw := clampedSpatialHeatFrequency_pos hδ m z.1
        positivity
      unfold heatTimeWeight
      apply Continuous.mul (by fun_prop)
      exact continuous_const.div (continuous_const.add (hω.pow 2)) hden
  unfold clampedSpatialHeatCovariance heatTimeCovariance
  exact (by fun_prop : Continuous (fun z : SpatialReflectionMomentum × ℝ =>
    Real.exp (-t * ‖z.1‖ ^ 2))).mul (continuous_const.mul hcontinuous)

theorem clampedSpatialHeatCovariance_norm_le {t δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (m : ℝ)
    (k : SpatialReflectionMomentum) (u : ℝ) :
    ‖clampedSpatialHeatCovariance t δ m k u‖ ≤ heatTimeCovariance t δ 0 := by
  have hi : Integrable (heatTimeWeight t δ) := by
    simpa only [pow_zero, one_mul] using heatTimeWeight_moment_integrable ht hδ 0
  have hbound := norm_integral_le_of_norm_le hi
    (Eventually.of_forall (clampedSpatialHeatTimeIntegrand_bound hδ m k u))
  have he : Real.exp (-t * ‖k‖ ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold clampedSpatialHeatCovariance heatTimeCovariance
  simp only [mul_zero, Real.cos_zero, one_mul]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul,
    Real.norm_of_nonneg hc]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ‖∫ p : ℝ,
        Real.cos (p * u) * heatTimeWeight t (clampedSpatialHeatFrequency δ m k) p‖ :=
      mul_le_of_le_one_left (mul_nonneg hc (norm_nonneg _)) he
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc

theorem boundedSpatialReflection_joint_integrable
    {K : SpatialReflectionMomentum → ℝ → ℝ} {B : ℝ}
    (hK : Continuous (fun z : SpatialReflectionMomentum × ℝ => K z.1 z.2))
    (hB : 0 ≤ B) (hbound : ∀ k u, ‖K k u‖ ≤ B)
    {ψ : SpatialReflectionMomentum → ℝ} (hψ : Continuous ψ)
    (hiψ : Integrable (fun k => ψ k ^ 2))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
      ψ z.1 ^ 2 * (f z.2.1 * g z.2.2 * K z.1 (z.2.1 + z.2.2))) := by
  have hi : Integrable (fun z : ℝ × ℝ => ‖f z.1 * g z.2‖ * B) := by
    have hc := (reflectionPair_integrable (K := fun _ => B) continuous_const
      hf hg hfc hgc).norm
    simpa only [norm_mul, Real.norm_of_nonneg hB] using hc
  have hp := hiψ.mul_prod hi
  apply hp.mono'
  · have harg : Continuous (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
        (z.1, z.2.1 + z.2.2)) :=
      continuous_fst.prodMk (continuous_snd.fst.add continuous_snd.snd)
    have hk : Continuous (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
        K z.1 (z.2.1 + z.2.2)) := by
      simpa only [Function.comp_def] using hK.comp harg
    exact (((hψ.comp continuous_fst).pow 2).mul
      (((hf.comp continuous_snd.fst).mul (hg.comp continuous_snd.snd)).mul hk)).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), norm_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (hbound z.1 _) (norm_nonneg _)

/-- The full spatial momentum packet construction under exactly the local
positive-frequency condition, including zero mass away from zero momentum.
The comparison frequency floor disappears from the resulting covariance. -/
theorem heat_spatial_packet_of_positive_frequency {t m : ℝ}
    (ht : 0 < t) (k₀ : SpatialReflectionMomentum)
    (hfrequency : 0 < ‖k₀‖ ^ 2 + m ^ 2) {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) (ψ : SpatialReflectionMomentum → ℝ),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball k₀ R ∧
      (∀ k ∈ tsupport ψ, 0 < spatialHeatFrequency m k) ∧
      Integrable (fun k => ψ k ^ 2) ∧ 0 < (∫ k, ψ k ^ 2) ∧
      (∀ i j, Integrable (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
        ψ z.1 ^ 2 * (f i z.2.1 * f j z.2.2 *
          spatialHeatCovariance t m z.1 (z.2.1 + z.2.2)))) ∧
      Integrable (fun k => ψ k ^ 2 * spatialReflectionQuadratic t m f c k) ∧
      (∫ k, ψ k ^ 2 * spatialReflectionQuadratic t m f c k) < 0 := by
  classical
  have hω₀ : 0 < spatialHeatFrequency m k₀ := Real.sqrt_pos.2 hfrequency
  let δ := spatialHeatFrequency m k₀ / 2
  have hδ : 0 < δ := half_pos hω₀
  have hδω : δ < spatialHeatFrequency m k₀ := half_lt_self hω₀
  have hω : Continuous (spatialHeatFrequency m) := by
    unfold spatialHeatFrequency
    fun_prop
  obtain ⟨r, hr, hωr⟩ := Metric.mem_nhds_iff.mp
    (hω.continuousAt.eventually (eventually_gt_nhds hδω))
  obtain ⟨f, c, hf, _, hnegative⟩ :=
    heatTimeCovariance_smooth_negative_quadratic ht hω₀
  let K := clampedSpatialHeatCovariance t δ m
  let Q : SpatialReflectionMomentum → ℝ := fun k =>
    ∑ i, ∑ j, c i * c j * reflectionPair (K k) (f i) (f j)
  have hK : Continuous (fun z : SpatialReflectionMomentum × ℝ => K z.1 z.2) :=
    clampedSpatialHeatCovariance_joint_continuous ht hδ m
  have hB : 0 ≤ heatTimeCovariance t δ 0 := (heatTimeCovariance_zero_pos ht hδ).le
  have hbound : ∀ k u, ‖K k u‖ ≤ heatTimeCovariance t δ 0 :=
    clampedSpatialHeatCovariance_norm_le ht hδ m
  have hQ : Continuous Q := by
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    apply continuous_const.mul
    exact reflectionPair_parameter_continuous hK hB hbound
      (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1
  have hK₀ : K k₀ = fun u =>
      Real.exp (-t * ‖k₀‖ ^ 2) * heatTimeCovariance t (spatialHeatFrequency m k₀) u := by
    ext u
    exact clampedSpatialHeatCovariance_eq k₀ hδω.le t u
  have hQnegative : Q k₀ < 0 := by
    have heq : Q k₀ = Real.exp (-t * ‖k₀‖ ^ 2) *
        (∑ i, ∑ j, c i * c j *
          reflectionPair (heatTimeCovariance t (spatialHeatFrequency m k₀)) (f i) (f j)) := by
      dsimp only [Q]
      rw [hK₀]
      simp only [reflectionPair_const_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hnegative
  obtain ⟨ψ, hψ, hψc, hs, hi2, hp2, hiQ, hneg⟩ :=
    smooth_spatial_packet_of_negative hQ hQnegative (lt_min hR hr)
  have hsr : tsupport ψ ⊆ ball k₀ r := hs.trans (ball_subset_ball (min_le_right R r))
  have hsR : tsupport ψ ⊆ ball k₀ R := hs.trans (ball_subset_ball (min_le_left R r))
  have heq (k : SpatialReflectionMomentum) (hk : k ∈ tsupport ψ) :
      K k = spatialHeatCovariance t m k := by
    ext u
    exact clampedSpatialHeatCovariance_eq k (hωr (hsr hk)).le t u
  have hweighted : (fun k => ψ k ^ 2 * Q k) =
      fun k => ψ k ^ 2 * spatialReflectionQuadratic t m f c k := by
    funext k
    by_cases hk : ψ k = 0
    · simp [hk]
    · simp only [Q, heq k (subset_closure hk), spatialReflectionQuadratic]
  refine ⟨f, c, ψ, hf, hψ, hψc, hsR,
    (fun k hk => hδ.trans (hωr (hsr hk))), hi2, hp2, ?_, ?_, ?_⟩
  · intro i j
    have hi := boundedSpatialReflection_joint_integrable hK hB hbound hψ.continuous hi2
      (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1
    apply hi.congr
    filter_upwards with z
    by_cases hk : ψ z.1 = 0
    · simp [hk]
    · rw [heq z.1 (subset_closure hk)]
  · rwa [hweighted] at hiQ
  · rwa [hweighted] at hneg

/-- Actual normalizable Schwartz spatial probes at any positive frequency,
with the original covariance and no positive-mass restriction. -/
theorem heat_schwartz_packet_of_positive_frequency {t m : ℝ}
    (ht : 0 < t) (k₀ : SpatialReflectionMomentum)
    (hfrequency : 0 < ‖k₀‖ ^ 2 + m ^ 2) {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
        (φ : 𝓢(SpatialReflectionMomentum, ℂ)),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      MemLp (fun x => φ x) 2 volume ∧
      tsupport (𝓕 (fun x => φ x)) ⊆ ball k₀ R ∧
      (∀ k ∈ tsupport (𝓕 (fun x => φ x)), 0 < spatialHeatFrequency m k) ∧
      Integrable (fun k => ‖𝓕 (fun x => φ x) k‖ ^ 2) ∧
      0 < (∫ k, ‖𝓕 (fun x => φ x) k‖ ^ 2) ∧
      Integrable (fun k => ‖𝓕 (fun x => φ x) k‖ ^ 2 *
        spatialReflectionQuadratic t m f c k) ∧
      (∫ k, ‖𝓕 (fun x => φ x) k‖ ^ 2 * spatialReflectionQuadratic t m f c k) < 0 := by
  obtain ⟨f, c, ψ, hf, hψ, hψc, hs, hfreq, hi2, hp2, _, hiQ, hneg⟩ :=
    heat_spatial_packet_of_positive_frequency ht k₀ hfrequency hR
  obtain ⟨φ, hφ, hfourier⟩ := spatial_packet_schwartz_realization hψ hψc
  have hsupp : tsupport (𝓕 (fun x => φ x)) = tsupport ψ := by
    simp only [tsupport, Function.support, hfourier, Complex.ofReal_ne_zero]
  have hnorm (k : SpatialReflectionMomentum) : ‖𝓕 (fun x => φ x) k‖ ^ 2 = ψ k ^ 2 := by
    rw [hfourier]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨f, c, φ, hf, hφ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hsupp]
  · rwa [hsupp]
  · simpa only [hnorm] using hi2
  · simpa only [hnorm] using hp2
  · simpa only [hnorm] using hiQ
  · simpa only [hnorm] using hneg

/-- At zero mass every nonzero spatial momentum admits a normalizable
localized reflection-positivity witness. Its momentum support avoids the
zero-frequency point, including when the requested neighborhood contains it. -/
theorem heat_massless_schwartz_wavepacket_reflection_violation {t : ℝ}
    (ht : 0 < t) (k₀ : SpatialReflectionMomentum) (hk₀ : k₀ ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
        (φ : 𝓢(SpatialReflectionMomentum, ℂ)),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      MemLp (fun x => φ x) 2 volume ∧
      tsupport (𝓕 (fun x => φ x)) ⊆ ball k₀ R ∧
      (∀ k ∈ tsupport (𝓕 (fun x => φ x)), k ≠ 0) ∧
      Integrable (fun k => ‖𝓕 (fun x => φ x) k‖ ^ 2) ∧
      0 < (∫ k, ‖𝓕 (fun x => φ x) k‖ ^ 2) ∧
      Integrable (fun k => ‖𝓕 (fun x => φ x) k‖ ^ 2 *
        spatialReflectionQuadratic t 0 f c k) ∧
      (∫ k, ‖𝓕 (fun x => φ x) k‖ ^ 2 * spatialReflectionQuadratic t 0 f c k) < 0 := by
  have hfrequency : 0 < ‖k₀‖ ^ 2 + (0 : ℝ) ^ 2 := by
    have hn : 0 < ‖k₀‖ := norm_pos_iff.mpr hk₀
    positivity
  obtain ⟨f, c, φ, hf, hφ, hs, hfreq, hi2, hp2, hiQ, hneg⟩ :=
    heat_schwartz_packet_of_positive_frequency ht k₀ hfrequency hR
  refine ⟨f, c, φ, hf, hφ, hs, ?_, hi2, hp2, hiQ, hneg⟩
  intro k hk
  apply norm_pos_iff.mp
  simpa [spatialHeatFrequency] using hfreq k hk

end UV
