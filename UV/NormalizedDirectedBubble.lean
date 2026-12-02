import UV.GaussianDirectedE1Boundary

/-! Literal transport of both integrals in the subtracted Gaussian
decomposition, before the regulator limit. The proper-time integrability,
entire remainder and scalar boundary limits are established by the imported
analytic proofs. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

/-- The embedding also respects the total Bochner-integral convention:
nonintegrability of the first character forces nonintegrability of the pair. -/
theorem integral_directedEmbedding_unconditional {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) :
    (∫ x, Carrier.directedEmbedding (f x) ∂μ)=Carrier.directedEmbedding (∫ x, f x ∂μ) := by
  by_cases hi : Integrable f μ
  · exact integral_directedEmbedding hi
  · have hn : ¬ Integrable (fun x => Carrier.directedEmbedding (f x)) μ := by
      intro h
      exact hi h.fst
    rw [integral_undef hi, integral_undef hn, map_zero]

theorem intervalIntegral_directedEmbedding (f : ℝ → ℂ) (a b : ℝ) :
    (∫ x in a..b, Carrier.directedEmbedding (f x))=
      Carrier.directedEmbedding (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_directedEmbedding_unconditional, map_sub]

def standardDirectedBubble (m : ℝ) (z : ℂ) : Carrier.Algebra :=
  Carrier.carrierScalar ((16*Real.pi^2 : ℝ)⁻¹ : ℝ)*
    ∫ x in Icc (0 : ℝ) 1, Carrier.directedEmbedding (standardBubbleLog m z x)

def gaussianDirectedRemainder (t m : ℝ) (z : ℂ) : Carrier.Algebra :=
  Carrier.carrierScalar ((16*Real.pi^2 : ℝ)⁻¹ : ℝ)*
    ∫ x in Ioo (0 : ℝ) 1, ∫ W in (0 : ℝ)..gaussianWmin t x,
      Carrier.directedEmbedding (gaussianRemainderProperIntegrand m z x W)

def gaussianNormalizedDirectedBubble (t m : ℝ) (z : ℂ) : Carrier.Algebra :=
  standardDirectedBubble m z+gaussianDirectedRemainder t m z

theorem standard_directed_bubble_coefficient (m : ℝ) (z : ℂ) :
    standardDirectedBubble m z=Carrier.directedEmbedding (standardBubble m z) := by
  unfold standardDirectedBubble standardBubble
  rw [integral_directedEmbedding_unconditional, map_mul]
  congr 1
  apply Prod.ext <;> simp [Carrier.directedEmbedding, Carrier.carrierScalar, map_ofNat]

theorem standard_directed_bubble_log_ratio {m : ℝ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ bubbleCutDomain m) :
    standardDirectedBubble m z =
      Carrier.carrierScalar ((16*Real.pi^2 : ℝ)⁻¹ : ℝ)*
        ∫ x in Icc (0 : ℝ) 1, Carrier.directedEmbedding
          (Complex.log (((m^2 : ℝ) : ℂ)/
            (((m^2 : ℝ) : ℂ)-(bubbleFeynmanWeight x : ℂ)*z))) := by
  unfold standardDirectedBubble
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [standardBubbleLog_ratio hm hx hz]

theorem gaussian_directed_remainder_coefficient {t : ℝ} (ht : 0 < t) (m : ℝ) (z : ℂ) :
    gaussianDirectedRemainder t m z=Carrier.directedEmbedding (gaussianRemainder t m z) := by
  unfold gaussianDirectedRemainder
  simp_rw [intervalIntegral_directedEmbedding, integral_directedEmbedding_unconditional]
  rw [gaussian_remainder_proper_representation ht, map_mul]
  congr 1
  apply Prod.ext <;> simp [Carrier.directedEmbedding, Carrier.carrierScalar, map_ofNat]

theorem normalized_bubble_directed_transport {t : ℝ} (ht : 0 < t) (m : ℝ) (z : ℂ) :
    gaussianNormalizedDirectedBubble t m z=
      Carrier.directedEmbedding (gaussianNormalizedBubble t m z) := by
  rw [gaussianNormalizedDirectedBubble, standard_directed_bubble_coefficient,
    gaussian_directed_remainder_coefficient ht, ← map_add]
  rfl

theorem gaussian_directed_remainder_real {t : ℝ} (ht : 0 < t) (m s : ℝ) :
    gaussianDirectedRemainder t m (s : ℂ)=
      Carrier.carrierScalar ((gaussianRemainder t m (s : ℂ)).re : ℂ) := by
  rw [gaussian_directed_remainder_coefficient ht]
  have hi : (gaussianRemainder t m (s : ℂ)).im=0 := by
    rw [gaussian_remainder_real]
    exact Complex.ofReal_im _
  apply Prod.ext <;> apply Complex.ext <;>
    simp [Carrier.directedEmbedding, Carrier.carrierScalar, hi]

theorem gaussian_directed_remainder_boundary {t : ℝ} (ht : 0 < t) (m s η : ℝ) :
    Tendsto (fun ε : ℝ => gaussianDirectedRemainder t m ((s : ℂ)+(η*ε : ℝ)*I))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Carrier.carrierScalar ((gaussianRemainder t m (s : ℂ)).re : ℂ))) := by
  simp_rw [gaussian_directed_remainder_coefficient ht]
  have hz : Tendsto (fun ε : ℝ => (s : ℂ)+(η*ε : ℝ)*I)
      (𝓝[>] (0 : ℝ)) (𝓝 (s : ℂ)) := by
    have hc : Continuous (fun ε : ℝ => (s : ℂ)+(η*ε : ℝ)*I) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h := directedEmbedding_continuous.continuousAt.tendsto.comp
    (((gaussian_remainder_entire (m := m) ht.le) (s : ℂ)).continuousAt.tendsto.comp hz)
  have hr := gaussian_directed_remainder_real ht m s
  rw [gaussian_directed_remainder_coefficient ht] at hr
  rwa [hr] at h

theorem gaussian_directed_remainder_zero_jump {t : ℝ} (ht : 0 < t) (m s η : ℝ) :
    Tendsto (fun ε : ℝ =>
      gaussianDirectedRemainder t m ((s : ℂ)+(η*ε : ℝ)*I)-
        gaussianDirectedRemainder t m ((s : ℂ)-(η*ε : ℝ)*I))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : Carrier.Algebra)) := by
  have h := (gaussian_directed_remainder_boundary ht m s η).sub
    (gaussian_directed_remainder_boundary ht m s (-η))
  simpa only [neg_mul, Complex.ofReal_neg, ← sub_eq_add_neg, sub_self] using h

end UV
