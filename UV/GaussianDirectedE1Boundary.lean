import UV.GaussianE1Uniform

/-! The source's directed E1 integral is transported before the regulator
limit. Its extracted character equals the ordinary analytic rim coefficient. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

theorem integral_directedEmbedding {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hi : Integrable f μ) :
    (∫ x, Carrier.directedEmbedding (f x) ∂μ) = Carrier.directedEmbedding (∫ x, f x ∂μ) := by
  have hc : Integrable (fun x => conj (f x)) μ := by
    apply hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => (Complex.norm_conj (f x)).le)
  change (∫ x, (f x, conj (f x)) ∂μ) = (∫ x, f x ∂μ, conj (∫ x, f x ∂μ))
  rw [integral_pair hi hc, integral_conj]

def gaussianDirectedE1Bubble (t m : ℝ) (z : ℂ) : Carrier.Algebra :=
  Carrier.carrierScalar (Real.exp (2 * t * m ^ 2) / (16 * Real.pi ^ 2) : ℝ) *
    ∫ x in Ioo (0 : ℝ) 1,
      Carrier.directedEmbedding (complexExponentialIntegral (gaussianE1Argument t m z x))

theorem gaussian_directed_E1_eq_continuation {t m : ℝ} (ht : 0 < t) (hm : 0 < m)
    {z : ℂ} (hz : z ∈ bubbleCutDomain m) :
    gaussianDirectedE1Bubble t m z = Carrier.directedEmbedding (gaussianBubbleContinuation t m z) := by
  unfold gaussianDirectedE1Bubble
  rw [integral_directedEmbedding (gaussian_E1_integrable ht hm hz), gaussian_bubble_E1 ht hm hz,
    map_mul]
  congr 1
  apply Prod.ext
  · rfl
  · exact (Complex.conj_ofReal _).symm

theorem gaussian_directed_E1_boundary {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => gaussianDirectedE1Bubble t m ((s : ℂ) + (η * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.directedEmbedding (gaussianBubbleRim t m s η))) := by
  apply (gaussian_bubble_directed_rim_tendsto ht hm hs hη).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hη0 : η ≠ 0 := by intro he; simp [he] at hη
  apply (gaussian_directed_E1_eq_continuation ht hm ?_).symm
  right
  simpa using mul_ne_zero hη0 hεpos.ne'

theorem gaussian_directed_E1_boundary_coefficient {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => (gaussianDirectedE1Bubble t m
      ((s : ℂ) + (η * ε : ℝ) * I)).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussianBubbleRim t m s η)) :=
  continuous_fst.continuousAt.tendsto.comp (gaussian_directed_E1_boundary ht hm hs hη)

end UV
