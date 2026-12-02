import UV.RemainingSpatialReflection
import UV.RealDegree

/-! Literal spatial Fourier phases and the position/momentum pairing identity.
The physical convention here is exp(i p.x), without Mathlib's 2*pi in the phase.
The covariance's positive Fourier-normalization constant can be multiplied
after the identity without changing the sign of a reflection quadratic form. -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff BigOperators ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap

namespace UV

def physicalSpatialPhase (p x : SpatialReflectionMomentum) : ℂ :=
  Complex.exp ((⟪x, p⟫ : ℝ) * Complex.I)

def physicalSpatialFourier (φ : SpatialReflectionMomentum → ℂ)
    (p : SpatialReflectionMomentum) : ℂ :=
  ∫ x, physicalSpatialPhase p (-x) * φ x

def physicalSpatialCovariance (W : SpatialReflectionMomentum → ℂ)
    (x : SpatialReflectionMomentum) : ℂ :=
  ∫ p, physicalSpatialPhase p x * W p

def physicalSpatialPairing (W φ : SpatialReflectionMomentum → ℂ) : ℂ :=
  ∫ z : SpatialReflectionMomentum × SpatialReflectionMomentum,
    conj (φ z.1) * φ z.2 * physicalSpatialCovariance W (z.1 - z.2)

theorem physicalSpatialPhase_norm (p x : SpatialReflectionMomentum) :
    ‖physicalSpatialPhase p x‖ = 1 := by
  simp [physicalSpatialPhase, Complex.norm_exp]

theorem physicalSpatialPhase_conj_neg (p x : SpatialReflectionMomentum) :
    conj (physicalSpatialPhase p (-x)) = physicalSpatialPhase p x := by
  unfold physicalSpatialPhase
  rw [← Complex.exp_conj]
  congr 1
  simp [inner_neg_left]

theorem physicalSpatialPhase_sub (p x y : SpatialReflectionMomentum) :
    physicalSpatialPhase p (x - y) =
      physicalSpatialPhase p x * physicalSpatialPhase p (-y) := by
  unfold physicalSpatialPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [inner_sub_left, inner_neg_left, Complex.ofReal_sub, Complex.ofReal_neg]
  ring

/-- The exact conversion from the physical phase convention to Mathlib's
Fourier transform, including the momentum scaling by 1/(2*pi). -/
theorem physicalSpatialFourier_eq_mathlib (φ : SpatialReflectionMomentum → ℂ)
    (p : SpatialReflectionMomentum) :
    physicalSpatialFourier φ p = 𝓕 φ ((2 * Real.pi)⁻¹ • p) := by
  unfold physicalSpatialFourier
  rw [Real.fourierIntegral_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul]
  congr 1
  unfold physicalSpatialPhase
  congr 1
  simp only [inner_neg_left, inner_smul_right, Complex.ofReal_neg, Complex.ofReal_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- At each spatial momentum, the genuine two-position phase pairing is the
squared modulus of the physical Fourier transform. -/
theorem physicalSpatial_phase_pairing (φ : SpatialReflectionMomentum → ℂ)
    (p : SpatialReflectionMomentum) :
    (∫ z : SpatialReflectionMomentum × SpatialReflectionMomentum,
      conj (φ z.1) * φ z.2 * physicalSpatialPhase p (z.1 - z.2)) =
      (‖physicalSpatialFourier φ p‖ ^ 2 : ℝ) := by
  have he (x y : SpatialReflectionMomentum) :
      conj (φ x) * φ y * physicalSpatialPhase p (x - y) =
        conj (physicalSpatialPhase p (-x) * φ x) *
          (physicalSpatialPhase p (-y) * φ y) := by
    rw [map_mul, physicalSpatialPhase_conj_neg, physicalSpatialPhase_sub]
    ring
  simp_rw [he]
  change (∫ z : SpatialReflectionMomentum × SpatialReflectionMomentum,
    conj (physicalSpatialPhase p (-z.1) * φ z.1) *
      (physicalSpatialPhase p (-z.2) * φ z.2) ∂volume.prod volume) = _
  rw [integral_prod_mul
    (fun x : SpatialReflectionMomentum => conj (physicalSpatialPhase p (-x) * φ x))
    (fun y : SpatialReflectionMomentum => physicalSpatialPhase p (-y) * φ y), integral_conj]
  change conj (physicalSpatialFourier φ p) * physicalSpatialFourier φ p = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Absolute joint integrability needed for the spatial Fourier/Fubini
rewrite. The bound is exactly the product of three L1 functions. -/
theorem physicalSpatial_pairing_joint_integrable
    {W φ : SpatialReflectionMomentum → ℂ}
    (hφ : Continuous φ) (hiW : Integrable W) (hiφ : Integrable φ) :
    Integrable (fun z : (SpatialReflectionMomentum × SpatialReflectionMomentum) ×
        SpatialReflectionMomentum =>
      conj (φ z.1.1) * φ z.1.2 *
        (physicalSpatialPhase z.2 (z.1.1 - z.1.2) * W z.2)) := by
  have hb := (hiφ.norm.mul_prod hiφ.norm).mul_prod hiW.norm
  apply hb.mono'
  · have hc : Continuous (fun z : (SpatialReflectionMomentum × SpatialReflectionMomentum) ×
        SpatialReflectionMomentum =>
        conj (φ z.1.1) * φ z.1.2 * physicalSpatialPhase z.2 (z.1.1 - z.1.2)) := by
      unfold physicalSpatialPhase
      fun_prop
    have hmeas := hc.aestronglyMeasurable.mul (hiW.aestronglyMeasurable.comp_snd
      (μ := (volume : Measure SpatialReflectionMomentum).prod volume))
    apply hmeas.congr
    filter_upwards with z
    simp only [Pi.mul_apply]
    ring
  · filter_upwards with z
    simp only [norm_mul, RCLike.norm_conj, physicalSpatialPhase_norm, one_mul]
    exact le_rfl

/-- The actual position-space covariance pairing equals its diagonal
momentum-space form. Absolute integrability is derived before Fubini. -/
theorem physicalSpatial_pairing_eq_momentum
    {W φ : SpatialReflectionMomentum → ℂ}
    (hφ : Continuous φ) (hiW : Integrable W) (hiφ : Integrable φ) :
    physicalSpatialPairing W φ =
      ∫ p, ((‖physicalSpatialFourier φ p‖ ^ 2 : ℝ) : ℂ) * W p := by
  unfold physicalSpatialPairing physicalSpatialCovariance
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (physicalSpatial_pairing_joint_integrable hφ hiW hiφ)]
  apply integral_congr_ae
  filter_upwards with p
  have he (z : SpatialReflectionMomentum × SpatialReflectionMomentum) :
      conj (φ z.1) * φ z.2 * (physicalSpatialPhase p (z.1 - z.2) * W p) =
        (conj (φ z.1) * φ z.2 * physicalSpatialPhase p (z.1 - z.2)) * W p := by ring
  simp_rw [he]
  rw [integral_mul_const, physicalSpatial_phase_pairing]

/-- Fourier inversion and an explicit momentum dilation construct the
spatial Schwartz test function in the physical exp(-i p.x) convention. -/
theorem physicalSpatialPacket_realization {ψ : SpatialReflectionMomentum → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ φ : 𝓢(SpatialReflectionMomentum, ℂ),
      MemLp (fun x => φ x) 2 volume ∧
      ∀ p, physicalSpatialFourier (fun x => φ x) p = (ψ p : ℂ) := by
  have hc : HasCompactSupport (fun k => (ψ k : ℂ)) :=
    hψc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hd : ContDiff ℝ ∞ (fun k => (ψ k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hψ
  let Ψ : 𝓢(SpatialReflectionMomentum, ℂ) := hc.toSchwartzMap hd
  have hscale : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  let dilation : SpatialReflectionMomentum ≃L[ℝ] SpatialReflectionMomentum :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi) hscale)
  let Ψs : 𝓢(SpatialReflectionMomentum, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dilation Ψ
  let φ : 𝓢(SpatialReflectionMomentum, ℂ) := (SchwartzMap.fourierTransformCLE ℂ).symm Ψs
  refine ⟨φ, φ.memLp 2 volume, ?_⟩
  intro p
  rw [physicalSpatialFourier_eq_mathlib]
  have he := congrArg (fun f : 𝓢(SpatialReflectionMomentum, ℂ) => f ((2 * Real.pi)⁻¹ • p))
    ((SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply Ψs)
  change 𝓕 (fun x => φ x) ((2 * Real.pi)⁻¹ • p) =
    (ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • p)) : ℂ) at he
  simpa only [smul_smul, mul_inv_cancel₀ hscale, one_smul] using he

theorem spatialHeatCovariance_gaussian_bound {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (p : SpatialReflectionMomentum) (u : ℝ) :
    ‖spatialHeatCovariance t m p u‖ ≤
      Real.exp (-t * ‖p‖ ^ 2) * heatTimeCovariance t m 0 := by
  have hi : Integrable (heatTimeWeight t m) := by
    simpa only [pow_zero, one_mul] using heatTimeWeight_moment_integrable ht hm 0
  have hbound := norm_integral_le_of_norm_le hi
    (Eventually.of_forall (spatialHeatTimeIntegrand_bound hm p u))
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  unfold spatialHeatCovariance heatTimeCovariance
  simp only [mul_zero, Real.cos_zero, one_mul]
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_mul,
    Real.norm_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound hc) (Real.exp_nonneg _)

theorem spatialHeatCovariance_spatial_integrable {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (u : ℝ) : Integrable (fun p : SpatialReflectionMomentum => spatialHeatCovariance t m p u) := by
  have hg : Integrable (fun p : SpatialReflectionMomentum => Real.exp (-t * ‖p‖ ^ 2)) := by
    have h := (integrable_real_degree_gaussian (E := SpatialReflectionMomentum)
      (μ := volume) ht (show (0 : ℝ) ≤ 0 by rfl)).div_const 2
    simpa only [Real.rpow_zero, one_add_one_eq_two, neg_mul,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h
  apply (hg.mul_const (heatTimeCovariance t m 0)).mono'
  · have hc : Continuous (fun p : SpatialReflectionMomentum => spatialHeatCovariance t m p u) := by
      simpa only [Function.comp_def] using
        (spatialHeatCovariance_joint_continuous ht hm).comp
          (continuous_id.prodMk continuous_const : Continuous (fun p : SpatialReflectionMomentum => (p, u)))
    exact hc.aestronglyMeasurable
  · exact Eventually.of_forall (fun p => spatialHeatCovariance_gaussian_bound ht hm p u)

/-- Specialization of the coordinate-space pairing identity to the literal
massive heat covariance at each time separation. -/
theorem physical_heat_spatial_pairing_eq_momentum {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (u : ℝ) (φ : 𝓢(SpatialReflectionMomentum, ℂ)) :
    physicalSpatialPairing (fun p => (spatialHeatCovariance t m p u : ℂ)) (fun x => φ x) =
      ∫ p, ((‖physicalSpatialFourier (fun x => φ x) p‖ ^ 2 : ℝ) : ℂ) *
        (spatialHeatCovariance t m p u : ℂ) := by
  exact physicalSpatial_pairing_eq_momentum
    φ.continuous (spatialHeatCovariance_spatial_integrable ht hm u).ofReal φ.integrable

def physicalHeatReflectionPair (t m : ℝ) (φ : 𝓢(SpatialReflectionMomentum, ℂ))
    (f g : ℝ → ℝ) : ℂ :=
  ∫ z : ℝ × ℝ, (f z.1 : ℂ) * (g z.2 : ℂ) *
    physicalSpatialPairing (fun p => (spatialHeatCovariance t m p (z.1 + z.2) : ℂ))
      (fun x => φ x)

def physicalHeatReflectionQuadratic (t m : ℝ) (φ : 𝓢(SpatialReflectionMomentum, ℂ))
    (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ) : ℂ :=
  (((2 * Real.pi) ^ 3)⁻¹ : ℝ) *
    ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * physicalHeatReflectionPair t m φ (f i) (f j)

theorem packet_reflectionPair_integrable {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {ψ : SpatialReflectionMomentum → ℝ} (hψ : Continuous ψ)
    (hiψ : Integrable (fun p => ψ p ^ 2))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (fun p => ψ p ^ 2 * reflectionPair (spatialHeatCovariance t m p) f g) := by
  have hi := (spatialHeatReflection_joint_integrable ht hm hψ hiψ hf hg hfc hgc).integral_prod_left
  simpa only [integral_const_mul, reflectionPair] using hi

/-- The actual time-smeared position-space reflection pairing equals its
momentum-space pairing, with the constructed physical-convention packet. -/
theorem physical_heat_reflectionPair_eq {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (φ : 𝓢(SpatialReflectionMomentum, ℂ))
    {ψ : SpatialReflectionMomentum → ℝ} (hψ : Continuous ψ)
    (hiψ : Integrable (fun p => ψ p ^ 2))
    (hFourier : ∀ p, physicalSpatialFourier (fun x => φ x) p = (ψ p : ℂ))
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    physicalHeatReflectionPair t m φ f g =
      ((∫ p, ψ p ^ 2 * reflectionPair (spatialHeatCovariance t m p) f g) : ℝ) := by
  unfold physicalHeatReflectionPair
  simp_rw [physical_heat_spatial_pairing_eq_momentum ht hm _ φ, hFourier,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul,
    integral_complex_ofReal]
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]
  congr 1
  conv_lhs => simp only [← integral_const_mul]
  have he (z : ℝ × ℝ) (p : SpatialReflectionMomentum) :
      f z.1 * g z.2 * (ψ p ^ 2 * spatialHeatCovariance t m p (z.1 + z.2)) =
        ψ p ^ 2 * (f z.1 * g z.2 * spatialHeatCovariance t m p (z.1 + z.2)) := by ring
  simp_rw [he]
  have hswap : Integrable (Function.uncurry (fun (z : ℝ × ℝ) (p : SpatialReflectionMomentum) =>
      ψ p ^ 2 * (f z.1 * g z.2 * spatialHeatCovariance t m p (z.1 + z.2))))
      (volume.prod volume) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair, Prod.fst_swap, Prod.snd_swap] using
      (spatialHeatReflection_joint_integrable ht hm hψ hiψ hf hg hfc hgc).swap
  rw [integral_integral_swap hswap]
  simp only [integral_const_mul, reflectionPair]

theorem packet_reflectionQuadratic_sum_integrals {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {ψ : SpatialReflectionMomentum → ℝ} (hψ : Continuous ψ)
    (hiψ : Integrable (fun p => ψ p ^ 2))
    {f : Fin 2 → ℝ → ℝ} (hf : ∀ i, IsSmoothPositiveTimeProbe (f i))
    (c : Fin 2 → ℝ) :
    (∫ p, ψ p ^ 2 * spatialReflectionQuadratic t m f c p) =
      ∑ i, ∑ j, c i * c j *
        ∫ p, ψ p ^ 2 * reflectionPair (spatialHeatCovariance t m p) (f i) (f j) := by
  have hi (i j : Fin 2) := packet_reflectionPair_integrable ht hm hψ hiψ
    (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1
  have he (p : SpatialReflectionMomentum) : ψ p ^ 2 * spatialReflectionQuadratic t m f c p =
      ∑ i, ∑ j, (c i * c j) *
        (ψ p ^ 2 * reflectionPair (spatialHeatCovariance t m p) (f i) (f j)) := by
    unfold spatialReflectionQuadratic
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => (hi i j).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => (hi i j).const_mul _)]
  simp only [integral_const_mul]

/-- A strict negative reflection form for the actual position-space heat
covariance and actual square-integrable Schwartz spatial probes. The spatial
Fourier normalization is the manuscript's (2*pi)^(-3). -/
theorem physical_heat_position_reflection_violation {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    (p₀ : SpatialReflectionMomentum) {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
        (φ : 𝓢(SpatialReflectionMomentum, ℂ)),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      MemLp (fun x => φ x) 2 volume ∧
      tsupport (physicalSpatialFourier (fun x => φ x)) ⊆ ball p₀ R ∧
      (physicalHeatReflectionQuadratic t m φ f c).re < 0 := by
  obtain ⟨f, c, ψ, hf, hψ, hψc, hs, hi2, _, _, _, _, hneg⟩ :=
    heat_spatial_wavepacket_reflection_violation ht hm p₀ hR
  obtain ⟨φ, hφ, hFourier⟩ := physicalSpatialPacket_realization hψ hψc
  have hsupp : tsupport (physicalSpatialFourier (fun x => φ x)) = tsupport ψ := by
    simp only [tsupport, Function.support, hFourier, Complex.ofReal_ne_zero]
  refine ⟨f, c, φ, hf, hφ, hsupp ▸ hs, ?_⟩
  have hp (i j : Fin 2) := physical_heat_reflectionPair_eq ht hm φ hψ.continuous hi2 hFourier
    (hf i).1.continuous (hf j).1.continuous (hf i).2.1 (hf j).2.1
  unfold physicalHeatReflectionQuadratic
  simp_rw [hp, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← packet_reflectionQuadratic_sum_integrals ht hm hψ.continuous hi2 hf c]
  exact mul_neg_of_pos_of_neg (by positivity) hneg

end UV
