import UV.SpatialFourierPairing
import UV.SpatialHeatIntegrability
import UV.RemainingMasslessSpatialReflection

/-! Literal position-space heat reflection violation at every positive
frequency, including zero mass away from zero spatial momentum. -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology BigOperators ComplexConjugate FourierTransform SchwartzMap

namespace UV

/-- Identification with the manuscript's literal complex time Fourier
covariance at each positive frequency. -/
theorem spatialHeatCovariance_eq_timeFourier {t m : ℝ} (ht : 0 < t)
    (p : SpatialReflectionMomentum) (hfrequency : 0 < spatialHeatFrequency m p) (u : ℝ) :
    (spatialHeatCovariance t m p u : ℂ) =
      (Real.exp (-t * ‖p‖ ^ 2) : ℂ) * heatTimeFourierCovariance t (spatialHeatFrequency m p) u := by
  rw [heatTimeFourierCovariance_eq_real ht hfrequency]
  simp only [spatialHeatCovariance, Complex.ofReal_mul]

/-- The position-space kernel is the original iterated space/time Fourier
kernel. At zero mass its sole exceptional spatial mode is a null singleton. -/
theorem physical_heat_covariance_eq_iterated_timeFourier {t : ℝ} (ht : 0 < t)
    (m u : ℝ) (x : SpatialReflectionMomentum) :
    physicalSpatialCovariance (fun p => (spatialHeatCovariance t m p u : ℂ)) x =
      ∫ p, physicalSpatialPhase p x *
        ((Real.exp (-t * ‖p‖ ^ 2) : ℂ) * heatTimeFourierCovariance t (spatialHeatFrequency m p) u) := by
  have hne : ∀ᵐ p : SpatialReflectionMomentum, p ≠ 0 := by
    rw [ae_iff]
    simp
  unfold physicalSpatialCovariance
  apply integral_congr_ae
  filter_upwards [hne] with p hp
  have hw : 0 < spatialHeatFrequency m p := by
    unfold spatialHeatFrequency
    apply Real.sqrt_pos.mpr
    have hr := sq_pos_of_pos (norm_pos_iff.mpr hp)
    nlinarith [sq_nonneg m]
  rw [spatialHeatCovariance_eq_timeFourier ht p hw u]

theorem physical_heat_spatial_pairing_all_mass {t : ℝ} (ht : 0 < t)
    (m u : ℝ) (φ : 𝓢(SpatialReflectionMomentum, ℂ)) :
    physicalSpatialPairing (fun p => (spatialHeatCovariance t m p u : ℂ)) (fun x => φ x) =
      ∫ p, ((‖physicalSpatialFourier (fun x => φ x) p‖ ^ 2 : ℝ) : ℂ) *
        (spatialHeatCovariance t m p u : ℂ) := by
  exact physicalSpatial_pairing_eq_momentum φ.continuous
    (spatialHeatCovariance_spatial_integrable_all_mass ht m u).ofReal φ.integrable

theorem physical_heat_reflectionPair_eq_of_joint_integrable {t m : ℝ} (ht : 0 < t)
    (φ : 𝓢(SpatialReflectionMomentum, ℂ))
    {ψ : SpatialReflectionMomentum → ℝ} {f g : ℝ → ℝ}
    (hFourier : ∀ p, physicalSpatialFourier (fun x => φ x) p = (ψ p : ℂ))
    (hjoint : Integrable (fun z : SpatialReflectionMomentum × (ℝ × ℝ) =>
      ψ z.1 ^ 2 * (f z.2.1 * g z.2.2 *
        spatialHeatCovariance t m z.1 (z.2.1 + z.2.2)))) :
    physicalHeatReflectionPair t m φ f g =
      ((∫ p, ψ p ^ 2 * reflectionPair (spatialHeatCovariance t m p) f g) : ℝ) := by
  unfold physicalHeatReflectionPair
  simp_rw [physical_heat_spatial_pairing_all_mass ht m _ φ, hFourier,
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
      hjoint.swap
  rw [integral_integral_swap hswap]
  simp only [integral_const_mul, reflectionPair]

theorem packet_reflectionQuadratic_sum_of_integrable (t m : ℝ)
    (ψ : SpatialReflectionMomentum → ℝ) (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
    (hi : ∀ i j, Integrable (fun p => ψ p ^ 2 *
      reflectionPair (spatialHeatCovariance t m p) (f i) (f j))) :
    (∫ p, ψ p ^ 2 * spatialReflectionQuadratic t m f c p) =
      ∑ i, ∑ j, c i * c j *
        ∫ p, ψ p ^ 2 * reflectionPair (spatialHeatCovariance t m p) (f i) (f j) := by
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

/-- Actual physical-convention, position-space, normalizable spatial-packet
reflection violation under precisely the local positive-frequency condition.
No positive lower mass or substituted covariance is assumed. -/
theorem physical_heat_position_reflection_violation_positive_frequency {t m : ℝ}
    (ht : 0 < t) (p₀ : SpatialReflectionMomentum)
    (hfrequency : 0 < ‖p₀‖ ^ 2 + m ^ 2) {R : ℝ} (hR : 0 < R) :
    ∃ (f : Fin 2 → ℝ → ℝ) (c : Fin 2 → ℝ)
        (φ : 𝓢(SpatialReflectionMomentum, ℂ)),
      (∀ i, IsSmoothPositiveTimeProbe (f i)) ∧
      MemLp (fun x => φ x) 2 volume ∧
      tsupport (physicalSpatialFourier (fun x => φ x)) ⊆ ball p₀ R ∧
      (∀ p ∈ tsupport (physicalSpatialFourier (fun x => φ x)),
        0 < spatialHeatFrequency m p) ∧
      (physicalHeatReflectionQuadratic t m φ f c).re < 0 := by
  obtain ⟨f, c, ψ, hf, hψ, hψc, hs, hfreq, _, _, hjoint, _, hneg⟩ :=
    heat_spatial_packet_of_positive_frequency ht p₀ hfrequency hR
  obtain ⟨φ, hφ, hFourier⟩ := physicalSpatialPacket_realization hψ hψc
  have hsupp : tsupport (physicalSpatialFourier (fun x => φ x)) = tsupport ψ := by
    simp only [tsupport, Function.support, hFourier, Complex.ofReal_ne_zero]
  refine ⟨f, c, φ, hf, hφ, hsupp ▸ hs, ?_, ?_⟩
  · rwa [hsupp]
  · have hp (i j : Fin 2) := physical_heat_reflectionPair_eq_of_joint_integrable ht φ
      hFourier (hjoint i j)
    have hi (i j : Fin 2) : Integrable (fun p => ψ p ^ 2 *
        reflectionPair (spatialHeatCovariance t m p) (f i) (f j)) := by
      simpa only [integral_const_mul, reflectionPair] using (hjoint i j).integral_prod_left
    unfold physicalHeatReflectionQuadratic
    simp_rw [hp, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← packet_reflectionQuadratic_sum_of_integrable t m ψ f c hi]
    exact mul_neg_of_pos_of_neg (by positivity) hneg

end UV
