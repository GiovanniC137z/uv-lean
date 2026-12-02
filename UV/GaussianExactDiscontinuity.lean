import UV.StandardBoundaryBound
import UV.StableDirectedBoundary

/-! The jump and absorptive coefficient of the actual Gaussian continuation.
The logarithmic boundary was obtained by dominated convergence; here its
imaginary integral is evaluated, and reflection supplies the opposite rim. -/

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

namespace UV

theorem standardBubble_conj {m : ℝ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ bubbleCutDomain m) :
    standardBubble m (conj z) = conj (standardBubble m z) := by
  have hc : Complex.log ((m ^ 2 : ℝ) : ℂ) = (Real.log (m ^ 2) : ℂ) :=
    (Complex.ofReal_log (sq_nonneg m)).symm
  unfold standardBubble
  rw [map_mul, ← integral_conj]
  simp only [map_inv₀, Complex.conj_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hd := bubble_denominator_slit hm hx hz
  unfold standardBubbleLog
  rw [hc]
  have hden : ((m ^ 2 : ℝ) : ℂ) - (bubbleFeynmanWeight x : ℂ) * conj z =
      conj (((m ^ 2 : ℝ) : ℂ) - (bubbleFeynmanWeight x : ℂ) * z) := by simp
  rw [hden, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hd)]
  simp only [map_sub, Complex.conj_ofReal]

theorem gaussianRemainder_conj (t m : ℝ) (z : ℂ) :
    gaussianRemainder t m (conj z) = conj (gaussianRemainder t m z) := by
  unfold gaussianRemainder
  rw [map_mul, ← integral_conj]
  simp only [map_inv₀, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun p => by
    simp [gaussianRemainderUnitIntegrand, map_mul, map_sub, ← Complex.exp_conj])

theorem gaussianBubbleContinuation_conj {m : ℝ} (hm : 0 < m) (t : ℝ) {z : ℂ}
    (hz : z ∈ bubbleCutDomain m) :
    gaussianBubbleContinuation t m (conj z) = conj (gaussianBubbleContinuation t m z) := by
  unfold gaussianBubbleContinuation gaussianNormalizedBubble
  rw [map_add, map_mul, map_add, standardBubble_conj hm hz, gaussianRemainder_conj]
  simp only [Complex.conj_ofReal]

theorem standard_boundary_negative_iff {m s : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) (x : ℝ) :
    standardBubbleRealDenominator m s x < 0 ↔
      x ∈ Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s) := by
  have hspos : 0 < s := lt_trans (by positivity) hs
  obtain ⟨hb0, _, _⟩ := standard_boundary_beta_bounds hm hs
  have hroot : standardBoundaryRootMinus m s ≤ standardBoundaryRootPlus m s := by
    unfold standardBoundaryRootMinus standardBoundaryRootPlus
    linarith
  rw [standard_boundary_denominator_factor hm hs x]
  constructor
  · intro hn
    have hp : (x - standardBoundaryRootMinus m s) *
        (x - standardBoundaryRootPlus m s) < 0 := by
      nlinarith
    rcases mul_neg_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso
      linarith
  · rintro ⟨hlo, hhi⟩
    exact mul_neg_of_pos_of_neg (mul_pos hspos (sub_pos.mpr hlo)) (sub_neg.mpr hhi)

theorem standard_bubble_upper_boundary_im {m s : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) :
    (standardBubbleUpperBoundary m s).im = standardBoundaryBeta m s / (16 * Real.pi) := by
  have hI := standard_bubble_upper_log_integrable m s
  have him : (fun x : ℝ => (standardBubbleUpperLog m s x).im) =
      (Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s)).indicator
        (fun _ : ℝ => Real.pi) := by
    funext x
    unfold standardBubbleUpperLog
    simp only [Complex.add_im, Complex.ofReal_im, zero_add]
    simp only [standard_boundary_negative_iff hm hs x]
    by_cases hx : x ∈ Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s)
    · simp [hx]
    · simp [hx]
  have hsubset : Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s) ⊆
      Icc (0 : ℝ) 1 := by
    obtain ⟨hr₁, hr₂⟩ := standard_boundary_roots_mem hm hs
    intro x hx
    exact ⟨hr₁.1.trans hx.1.le, hx.2.le.trans hr₂.2⟩
  have hlen : volume.real (Ioo (standardBoundaryRootMinus m s) (standardBoundaryRootPlus m s)) =
      standardBoundaryBeta m s := by
    obtain ⟨hb, _, _⟩ := standard_boundary_beta_bounds hm hs
    rw [Real.volume_real_Ioo, standardBoundaryRootMinus, standardBoundaryRootPlus]
    have he : (1 + standardBoundaryBeta m s) / 2 - (1 - standardBoundaryBeta m s) / 2 =
        standardBoundaryBeta m s := by ring
    rw [he, max_eq_left hb]
  have hphase : (∫ x in Icc (0 : ℝ) 1, (standardBubbleUpperLog m s x).im) =
      Real.pi * standardBoundaryBeta m s := by
    rw [him, integral_indicator_const _ measurableSet_Ioo,
      measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsubset, hlen,
      smul_eq_mul, mul_comm]
  unfold standardBubbleUpperBoundary
  rw [← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have himint : (∫ x in Icc (0 : ℝ) 1, standardBubbleUpperLog m s x).im =
      ∫ x in Icc (0 : ℝ) 1, (standardBubbleUpperLog m s x).im := (integral_im hI).symm
  rw [himint, hphase]
  field_simp

/-- Boundary of the actual continuation, with its real Euclidean subtraction. -/
def gaussianBubbleUpperBoundary (t m s : ℝ) : ℂ :=
  (Real.exp (2 * t * m ^ 2) : ℂ) * gaussianNormalizedBubbleUpperBoundary t m s +
    (gaussianBubbleEuclidean t m 0 : ℂ)

theorem gaussian_bubble_upper_boundary_tendsto {t m s : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ => gaussianBubbleContinuation t m ((s : ℂ) + (ε : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussianBubbleUpperBoundary t m s)) :=
  (tendsto_const_nhds.mul (gaussian_normalized_bubble_upper_boundary_tendsto ht hm hs)).add
    tendsto_const_nhds

theorem gaussian_bubble_lower_boundary_tendsto {t m s : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ => gaussianBubbleContinuation t m ((s : ℂ) - (ε : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (conj (gaussianBubbleUpperBoundary t m s))) := by
  have h := Complex.continuous_conj.continuousAt.tendsto.comp
    (gaussian_bubble_upper_boundary_tendsto ht hm hs)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  have hz : (s : ℂ) + (ε : ℂ) * I ∈ bubbleCutDomain m := by
    right
    simpa using hεpos.ne'
  have href := gaussianBubbleContinuation_conj hm t hz
  simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ← sub_eq_add_neg] using href.symm

theorem gaussian_bubble_upper_boundary_im {m s : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) (t : ℝ) :
    (gaussianBubbleUpperBoundary t m s).im =
      Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (16 * Real.pi) := by
  unfold gaussianBubbleUpperBoundary gaussianNormalizedBubbleUpperBoundary
  rw [gaussian_remainder_real]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  rw [standard_bubble_upper_boundary_im hm hs]
  ring

def gaussianBubbleRim (t m s η : ℝ) : ℂ :=
  ((gaussianBubbleUpperBoundary t m s).re : ℂ) +
    (η : ℂ) * ((gaussianBubbleUpperBoundary t m s).im : ℂ) * I

theorem gaussian_bubble_rim_tendsto {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => gaussianBubbleContinuation t m ((s : ℂ) + (η * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gaussianBubbleRim t m s η)) := by
  rcases sq_eq_one_iff.mp hη with hη | hη
  · subst η
    simpa [gaussianBubbleRim, Complex.re_add_im] using gaussian_bubble_upper_boundary_tendsto ht hm hs
  · subst η
    have hr : gaussianBubbleRim t m s (-1) = conj (gaussianBubbleUpperBoundary t m s) := by
      apply Complex.ext <;> simp [gaussianBubbleRim]
    rw [hr]
    simpa only [neg_one_mul, Complex.ofReal_neg, neg_mul, one_mul, sub_eq_add_neg] using
      gaussian_bubble_lower_boundary_tendsto ht hm hs

theorem gaussian_bubble_coefficient_discontinuity {m s : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) (t η : ℝ) :
    gaussianBubbleRim t m s η - gaussianBubbleRim t m s (-η) =
      (η : ℂ) * I * (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s /
        (8 * Real.pi) : ℝ) := by
  unfold gaussianBubbleRim
  rw [gaussian_bubble_upper_boundary_im hm hs t]
  push_cast
  ring

theorem gaussian_bubble_directed_rim_tendsto {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 0 ≤ s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ => Carrier.directedEmbedding
      (gaussianBubbleContinuation t m ((s : ℂ) + (η * ε : ℝ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Carrier.directedEmbedding (gaussianBubbleRim t m s η))) :=
  directedEmbedding_continuous.continuousAt.tendsto.comp
    (gaussian_bubble_rim_tendsto ht hm hs hη)

theorem gaussian_bubble_directed_discontinuity {m s : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) (t η : ℝ) :
    Carrier.directedEmbedding (gaussianBubbleRim t m s η) -
      Carrier.directedEmbedding (gaussianBubbleRim t m s (-η)) =
        Carrier.carrierScalar (η : ℂ) * Carrier.directedEmbedding I *
          Carrier.carrierScalar (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s /
            (8 * Real.pi) : ℝ) := by
  rw [← map_sub, gaussian_bubble_coefficient_discontinuity hm hs t η, map_mul, map_mul]
  have hr (r : ℝ) : Carrier.directedEmbedding (r : ℂ) = Carrier.carrierScalar (r : ℂ) := by
    apply Prod.ext <;> simp [Carrier.directedEmbedding, Carrier.carrierScalar]
  rw [hr, hr]

theorem gaussian_bubble_coefficient_absorptive {m s η : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) (hη : η ^ 2 = 1) (t : ℝ) :
    (gaussianBubbleRim t m s η - gaussianBubbleRim t m s (-η)) /
      (2 * (η : ℂ) * I) =
        (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (16 * Real.pi) : ℝ) := by
  have hη0 : η ≠ 0 := by intro he; simp [he] at hη
  have hc : (η : ℂ) ≠ 0 := by exact_mod_cast hη0
  rw [gaussian_bubble_coefficient_discontinuity hm hs t η]
  push_cast
  field_simp
  ring

/-- Division by the directed imaginary unit uses the actual inverse in both
carrier characters, so it agrees with ordinary coefficient extraction. -/
theorem gaussian_bubble_directed_absorptive {m s η : ℝ} (hm : 0 < m)
    (hs : 4 * m ^ 2 < s) (hη : η ^ 2 = 1) (t : ℝ) :
    (Carrier.directedEmbedding (gaussianBubbleRim t m s η) -
      Carrier.directedEmbedding (gaussianBubbleRim t m s (-η))) *
        Carrier.carrierInverse (Carrier.directedEmbedding (2 * (η : ℂ) * I)) =
      Carrier.carrierScalar
        (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s / (16 * Real.pi) : ℝ) := by
  rw [Carrier.carrierInverse_directed, ← map_sub, ← map_mul, ← div_eq_mul_inv,
    gaussian_bubble_coefficient_absorptive hm hs hη t]
  apply Prod.ext
  · rfl
  · exact Complex.conj_ofReal _

theorem gaussian_bubble_jump_tendsto {t m s η : ℝ}
    (ht : 0 < t) (hm : 0 < m) (hs : 4 * m ^ 2 < s) (hη : η ^ 2 = 1) :
    Tendsto (fun ε : ℝ =>
      gaussianBubbleContinuation t m ((s : ℂ) + (η * ε : ℝ) * I) -
        gaussianBubbleContinuation t m ((s : ℂ) - (η * ε : ℝ) * I))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((η : ℂ) * I * (Real.exp (2 * t * m ^ 2) * standardBoundaryBeta m s /
        (8 * Real.pi) : ℝ))) := by
  have hs0 : 0 ≤ s := (lt_trans (by positivity) hs).le
  have h := (gaussian_bubble_rim_tendsto ht hm hs0 hη).sub
    (gaussian_bubble_rim_tendsto ht hm hs0 (η := -η) (by simpa using hη))
  rw [gaussian_bubble_coefficient_discontinuity hm hs t η] at h
  simpa only [neg_mul, Complex.ofReal_neg, ← sub_eq_add_neg] using h

end UV
