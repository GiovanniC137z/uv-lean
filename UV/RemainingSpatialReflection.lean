import UV.SmoothReflection
import Mathlib.Analysis.Distribution.FourierSchwartz

/-!
# Normalizable spatial momentum packets for the heat reflection obstruction

The paragraph after `prop:OS-counterexample` observes that the one-dimensional
obstruction persists for spatial wave packets.  This file constructs compactly
supported smooth spatial-momentum packets and proves a strictly negative,
absolutely integrable mixed-representation reflection quadratic form.  The
packet can be supported in any prescribed neighborhood of any fixed momentum.

The reflection integral is stated in spatial momentum representation.  A
separate theorem realizes every constructed packet as the actual Fourier
transform of a square-integrable Schwartz function.  No interacting OS result
is asserted.
-/

noncomputable section
open MeasureTheory Filter Set Function Metric
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap

namespace UV

abbrev SpatialReflectionMomentum := EuclideanSpace ℝ (Fin 3)

def spatialHeatFrequency (m : ℝ) (k : SpatialReflectionMomentum) : ℝ :=
  Real.sqrt (‖k‖ ^ 2 + m ^ 2)

theorem spatialHeatFrequency_pos {m : ℝ} (hm : 0 < m)
    (k : SpatialReflectionMomentum) : 0 < spatialHeatFrequency m k := by
  unfold spatialHeatFrequency
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg ‖k‖]

theorem spatialHeatFrequency_sq (m : ℝ) (k : SpatialReflectionMomentum) :
    spatialHeatFrequency m k ^ 2 = ‖k‖ ^ 2 + m ^ 2 := by
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

def spatialHeatCovariance (t m : ℝ) (k : SpatialReflectionMomentum) (u : ℝ) : ℝ :=
  Real.exp (-t * ‖k‖ ^ 2) * heatTimeCovariance t (spatialHeatFrequency m k) u

theorem spatialHeatTimeIntegrand_bound {t m : ℝ} (hm : 0 < m)
    (k : SpatialReflectionMomentum) (u p : ℝ) :
    ‖Real.cos (p * u) * heatTimeWeight t (spatialHeatFrequency m k) p‖ ≤
      heatTimeWeight t m p := by
  have hw := spatialHeatFrequency_pos hm k
  rw [norm_mul, Real.norm_eq_abs,
    Real.norm_of_nonneg (heatTimeWeight_pos (t := t) (p := p) hw).le]
  calc
    _ ≤ heatTimeWeight t (spatialHeatFrequency m k) p :=
      mul_le_of_le_one_left (heatTimeWeight_pos hw).le (Real.abs_cos_le_one _)
    _ ≤ heatTimeWeight t m p := by
      unfold heatTimeWeight
      rw [spatialHeatFrequency_sq]
      apply div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
      nlinarith [sq_nonneg ‖k‖]

theorem spatialHeatCovariance_joint_continuous {t m : ℝ} (ht : 0 < t) (hm : 0 < m) :
    Continuous (fun z : SpatialReflectionMomentum × ℝ =>
      spatialHeatCovariance t m z.1 z.2) := by
  have hi : Integrable (heatTimeWeight t m) := by
    simpa only [pow_zero, one_mul] using heatTimeWeight_moment_integrable ht hm 0
  have hcontinuous : Continuous (fun z : SpatialReflectionMomentum × ℝ =>
      ∫ p : ℝ, Real.cos (p * z.2) * heatTimeWeight t (spatialHeatFrequency m z.1) p) := by
    apply continuous_of_dominated (bound := heatTimeWeight t m)
    · intro z
      exact ((by fun_prop : Continuous (fun p : ℝ => Real.cos (p * z.2))).mul
        (heatTimeWeight_continuous t (spatialHeatFrequency_pos hm z.1))).aestronglyMeasurable
    · intro z
      exact Eventually.of_forall (spatialHeatTimeIntegrand_bound hm z.1 z.2)
    · exact hi
    · filter_upwards with p
      have hden : ∀ z : SpatialReflectionMomentum × ℝ,
          p ^ 2 + (‖z.1‖ ^ 2 + m ^ 2) ≠ 0 := by
        intro z
        have : 0 < p ^ 2 + (‖z.1‖ ^ 2 + m ^ 2) := by positivity
        exact this.ne'
      simp only [heatTimeWeight, spatialHeatFrequency_sq]
      apply Continuous.mul (by fun_prop)
      exact continuous_const.div (by fun_prop) hden
  unfold spatialHeatCovariance heatTimeCovariance
  exact (by fun_prop : Continuous (fun z : SpatialReflectionMomentum × ℝ =>
    Real.exp (-t * ‖z.1‖ ^ 2))).mul (continuous_const.mul hcontinuous)

theorem spatialHeatCovariance_norm_le {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (k : SpatialReflectionMomentum) (u : ℝ) :
    ‖spatialHeatCovariance t m k u‖ ≤ heatTimeCovariance t m 0 := by
  have hi : Integrable (heatTimeWeight t m) := by
    simpa only [pow_zero, one_mul] using heatTimeWeight_moment_integrable ht hm 0
  have hbound := norm_integral_le_of_norm_le hi
    (Eventually.of_forall (spatialHeatTimeIntegrand_bound hm k u))
  have he : Real.exp (-t * ‖k‖ ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold spatialHeatCovariance heatTimeCovariance
  simp only [mul_zero, Real.cos_zero, one_mul]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul,
    Real.norm_of_nonneg hc]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * ‖∫ p : ℝ,
        Real.cos (p * u) * heatTimeWeight t (spatialHeatFrequency m k) p‖ :=
      mul_le_of_le_one_left (mul_nonneg hc (norm_nonneg _)) he
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound hc

/-- Integrating a bounded jointly continuous covariance against two compact
time probes preserves continuity in the spatial parameter. -/
theorem reflectionPair_parameter_continuous
    {E : Type*} [TopologicalSpace E] [FirstCountableTopology E] {K : E → ℝ → ℝ} {B : ℝ}
    (hK : Continuous (fun z : E × ℝ => K z.1 z.2))
    (hB : 0 ≤ B) (hbound : ∀ k u, ‖K k u‖ ≤ B)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Continuous (fun k => reflectionPair (K k) f g) := by
  have hi : Integrable (fun z : ℝ × ℝ => ‖f z.1 * g z.2‖ * B) := by
    have hc := (reflectionPair_integrable (K := fun _ => B) continuous_const
      hf hg hfc hgc).norm
    simpa only [norm_mul, Real.norm_of_nonneg hB] using hc
  unfold reflectionPair
  apply continuous_of_dominated (bound := fun z : ℝ × ℝ => ‖f z.1 * g z.2‖ * B)
  · intro k
    have hk : Continuous (fun z : ℝ × ℝ => K k (z.1 + z.2)) :=
      hK.comp (continuous_const.prodMk (continuous_fst.add continuous_snd))
    exact (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).mul hk).aestronglyMeasurable
  · intro k
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound k _) (norm_nonneg _)
  · exact hi
  · filter_upwards with z
    exact continuous_const.mul (hK.comp (continuous_id.prodMk continuous_const))

/-- A smooth, compactly supported, nonzero square-integrable momentum packet
turns a strict pointwise continuous obstruction into a genuine negative integral.
The support may be made arbitrarily small. -/
theorem smooth_spatial_packet_of_negative
    {Q : SpatialReflectionMomentum → ℝ} (hQ : Continuous Q)
    {k₀ : SpatialReflectionMomentum} (hnegative : Q k₀ < 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ ψ : SpatialReflectionMomentum → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball k₀ R ∧
      Integrable (fun k => ψ k ^ 2) ∧ 0 < (∫ k, ψ k ^ 2) ∧
      Integrable (fun k => ψ k ^ 2 * Q k) ∧
      (∫ k, ψ k ^ 2 * Q k) < 0 := by
  obtain ⟨r, hr, hQr⟩ := Metric.mem_nhds_iff.mp
    (hQ.continuousAt.eventually (eventually_lt_nhds hnegative))
  let b : ContDiffBump k₀ :=
    { rIn := min r R / 4
      rOut := min r R / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by have := lt_min hr hR; linarith }
  let ψ : SpatialReflectionMomentum → ℝ := b.normed volume
  have hψ : Continuous ψ := b.continuous_normed
  have hψc : HasCompactSupport ψ := b.hasCompactSupport_normed
  have hs : tsupport ψ = closedBall k₀ (min r R / 2) := b.tsupport_normed_eq
  have hsR : tsupport ψ ⊆ ball k₀ R := by
    rw [hs]
    apply closedBall_subset_ball
    have := min_le_right r R
    have := lt_min hr hR
    linarith
  have hsr : tsupport ψ ⊆ ball k₀ r := by
    rw [hs]
    apply closedBall_subset_ball
    have := min_le_left r R
    have := lt_min hr hR
    linarith
  have hψ₀ : ψ k₀ ≠ 0 := by
    change k₀ ∈ support (b.normed volume)
    rw [b.support_normed_eq]
    exact mem_ball_self b.rOut_pos
  have hc2 : HasCompactSupport (fun k => ψ k ^ 2) := by
    simpa only [pow_two] using hψc.mul_right (f' := ψ)
  have hi2 : Integrable (fun k => ψ k ^ 2) :=
    (hψ.pow 2).integrable_of_hasCompactSupport hc2
  have hp2 : 0 < ∫ k, ψ k ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (hψ.pow 2) hi2
      (fun k => sq_nonneg _) (pow_ne_zero 2 hψ₀)
  have hiQ : Integrable (fun k => ψ k ^ 2 * Q k) :=
    ((hψ.pow 2).mul hQ).integrable_of_hasCompactSupport hc2.mul_right
  have hnonneg : 0 ≤ fun k => -(ψ k ^ 2 * Q k) := by
    intro k
    by_cases hk : ψ k = 0
    · simp [hk]
    · have hq : Q k < 0 := hQr (hsr (subset_closure hk))
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq.le)
  have hpos : 0 < ∫ k, -(ψ k ^ 2 * Q k) :=
    integral_pos_of_integrable_nonneg_nonzero ((hψ.pow 2).mul hQ).neg hiQ.neg
      hnonneg (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hψ₀) hnegative.ne))
  rw [integral_neg] at hpos
  exact ⟨ψ, b.contDiff_normed, hψc, hsR, hi2, hp2, hiQ, by linarith⟩

/-- A constructed smooth compact momentum packet is the actual Fourier
transform of a square-integrable Schwartz spatial test function.  Fourier
inversion, rather than a distributional single mode, supplies this function. -/
theorem spatial_packet_schwartz_realization {ψ : SpatialReflectionMomentum → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ φ : 𝓢(SpatialReflectionMomentum, ℂ),
      MemLp (fun x => φ x) 2 volume ∧
      ∀ k, 𝓕 (fun x => φ x) k = (ψ k : ℂ) := by
  have hc : HasCompactSupport (fun k => (ψ k : ℂ)) :=
    hψc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hd : ContDiff ℝ ∞ (fun k => (ψ k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ
  let Ψ : 𝓢(SpatialReflectionMomentum, ℂ) := hc.toSchwartzMap hd
  let φ : 𝓢(SpatialReflectionMomentum, ℂ) := (SchwartzMap.fourierTransformCLE ℂ).symm Ψ
  refine ⟨φ, φ.memLp 2 volume, ?_⟩
  intro k
  exact congrArg (fun f : 𝓢(SpatialReflectionMomentum, ℂ) => f k)
    ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply Ψ)

def spatialReflectionQuadratic (t m : ℝ) (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
    (k : SpatialReflectionMomentum) : ℝ :=
  ∑ i, ∑ j, c i * c j * reflectionPair (spatialHeatCovariance t m k) (f i) (f j)

theorem reflectionPair_const_mul (a : ℝ) (K f g : ℝ → ℝ) :
    reflectionPair (fun u => a * K u) f g = a * reflectionPair K f g := by
  unfold reflectionPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem spatialReflectionQuadratic_continuous {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {f : Fin 2 → ℝ → ℝ} (hf : ∀ i, IsSmoothPositiveTimeProbe (f i))
    (c : Fin 2 → ℝ) : Continuous (spatialReflectionQuadratic t m f c) := by
  unfold spatialReflectionQuadratic
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  apply continuous_const.mul
  exact reflectionPair_parameter_continuous (spatialHeatCovariance_joint_continuous ht hm)
    (heatTimeCovariance_zero_pos ht hm).le (spatialHeatCovariance_norm_le ht hm)
    (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1

/-- Each spatial/time term has a genuine absolute product integral.  This is
stronger than integrability of the finite quadratic sum after cancellation. -/
theorem spatialHeatReflection_joint_integrable {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {ψ : SpatialReflectionMomentum → ℝ} (hψ : Continuous ψ)
    (hiψ : Integrable (fun k => ψ k ^ 2))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
      ψ z.1 ^ 2 * (f z.2.1 * g z.2.2 *
        spatialHeatCovariance t m z.1 (z.2.1 + z.2.2))) := by
  let B := heatTimeCovariance t m 0
  have hB : 0 ≤ B := (heatTimeCovariance_zero_pos ht hm).le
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
        spatialHeatCovariance t m z.1 (z.2.1 + z.2.2)) := by
      simpa only [Function.comp_def] using
        (spatialHeatCovariance_joint_continuous ht hm).comp harg
    have hcont : Continuous (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
        ψ z.1 ^ 2 * (f z.2.1 * g z.2.2 *
          spatialHeatCovariance t m z.1 (z.2.1 + z.2.2))) :=
      ((hψ.comp continuous_fst).pow 2).mul
        (((hf.comp continuous_snd.fst).mul (hg.comp continuous_snd.snd)).mul hk)
    exact hcont.aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), norm_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (spatialHeatCovariance_norm_le ht hm _ _)
      (norm_nonneg _)

/-- The heat obstruction survives a smooth normalizable spatial momentum
packet near any prescribed momentum, at positive mass and positive depth.
Both the time probes and the spatial packet are constructed.  Every displayed
integral is absolutely integrable, and the packet has strictly positive finite
squared norm. -/
theorem heat_spatial_wavepacket_reflection_violation {t m : ℝ}
    (ht : 0 < t) (hm : 0 < m) (k₀ : SpatialReflectionMomentum)
    {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) (ψ : SpatialReflectionMomentum → ℝ),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball k₀ R ∧
      Integrable (fun k => ψ k ^ 2) ∧ 0 < (∫ k, ψ k ^ 2) ∧
      (∀ k i j, Integrable (fun z : ℝ × ℝ =>
        f i z.1 * f j z.2 * spatialHeatCovariance t m k (z.1 + z.2))) ∧
      (∀ i j, Integrable (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
        ψ z.1 ^ 2 * (f i z.2.1 * f j z.2.2 *
          spatialHeatCovariance t m z.1 (z.2.1 + z.2.2)))) ∧
      Integrable (fun k => ψ k ^ 2 * spatialReflectionQuadratic t m f c k) ∧
      (∫ k, ψ k ^ 2 * spatialReflectionQuadratic t m f c k) < 0 := by
  classical
  obtain ⟨f, c, hf, _, hnegative⟩ := heatTimeCovariance_smooth_negative_quadratic ht
    (spatialHeatFrequency_pos hm k₀)
  have hQnegative : spatialReflectionQuadratic t m f c k₀ < 0 := by
    have heq : spatialReflectionQuadratic t m f c k₀ =
        Real.exp (-t * ‖k₀‖ ^ 2) *
          (∑ i, ∑ j, c i * c j *
            reflectionPair (heatTimeCovariance t (spatialHeatFrequency m k₀)) (f i) (f j)) := by
      unfold spatialReflectionQuadratic spatialHeatCovariance
      simp only [reflectionPair_const_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hnegative
  obtain ⟨ψ, hψ, hψc, hs, hi2, hp2, hiQ, hneg⟩ :=
    smooth_spatial_packet_of_negative (spatialReflectionQuadratic_continuous ht hm hf c)
      hQnegative hR
  refine ⟨f, c, ψ, hf, hψ, hψc, hs, hi2, hp2, ?_, ?_, hiQ, hneg⟩
  · intro k i j
    have harg : Continuous (fun u : ℝ => (k, u)) := continuous_const.prodMk continuous_id
    have hk : Continuous (spatialHeatCovariance t m k) := by
      simpa only [Function.comp_def] using
        (spatialHeatCovariance_joint_continuous ht hm).comp harg
    exact reflectionPair_integrable hk
      (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1
  · intro i j
    exact spatialHeatReflection_joint_integrable ht hm hψ.continuous hi2
      (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1

/-- The obstruction with an actual normalizable Schwartz spatial test
function. Its Fourier transform is compactly localized near the requested
momentum, and its squared modulus weights the negative reflection integral. -/
theorem heat_schwartz_wavepacket_reflection_violation {t m : ℝ}
    (ht : 0 < t) (hm : 0 < m) (k₀ : SpatialReflectionMomentum)
    {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
        (φ : 𝓢(SpatialReflectionMomentum, ℂ)),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      MemLp (fun x => φ x) 2 volume ∧
      tsupport (𝓕 (fun x => φ x)) ⊆ ball k₀ R ∧
      Integrable (fun k => ‖𝓕 (fun x => φ x) k‖ ^ 2) ∧
      0 < (∫ k, ‖𝓕 (fun x => φ x) k‖ ^ 2) ∧
      Integrable (fun k => ‖𝓕 (fun x => φ x) k‖ ^ 2 *
        spatialReflectionQuadratic t m f c k) ∧
      (∫ k, ‖𝓕 (fun x => φ x) k‖ ^ 2 * spatialReflectionQuadratic t m f c k) < 0 := by
  obtain ⟨f, c, ψ, hf, hψ, hψc, hs, hi2, hp2, _, _, hiQ, hneg⟩ :=
    heat_spatial_wavepacket_reflection_violation ht hm k₀ hR
  obtain ⟨φ, hφ, hfourier⟩ := spatial_packet_schwartz_realization hψ hψc
  have hsupp : tsupport (𝓕 (fun x => φ x)) = tsupport ψ := by
    simp only [tsupport, Function.support, hfourier, Complex.ofReal_ne_zero]
  have hnorm (k : SpatialReflectionMomentum) : ‖𝓕 (fun x => φ x) k‖ ^ 2 = ψ k ^ 2 := by
    rw [hfourier]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨f, c, φ, hf, hφ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsupp]
    exact hs
  · simpa only [hnorm] using hi2
  · simpa only [hnorm] using hp2
  · simpa only [hnorm] using hiQ
  · simpa only [hnorm] using hneg

end UV
