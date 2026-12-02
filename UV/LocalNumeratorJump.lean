import UV.LocalPlemeljMultipliers
import UV.CompleteCarrierLines
import UV.StableDirectedBoundary

/-! Tested numerator discontinuities and their complete directed transport.
All limits here are limits of actual regulated integrals. The separate C1
multiplier theorem permits regulated numerators under the exact sufficient
condition stated in the manuscript. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology Interval

namespace UV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem localPrincipalValue_sub {R : ℝ} (hR : 0 < R) {f g : ℝ → E}
    (hfc : ContinuousOn f (Icc (-R) R)) (hfd : DifferentiableAt ℝ f 0)
    (hgc : ContinuousOn g (Icc (-R) R)) (hgd : DifferentiableAt ℝ g 0) :
    localPrincipalValue R (fun x => f x - g x) =
      localPrincipalValue R f - localPrincipalValue R g := by
  have he : dslope (fun x => f x - g x) 0 = fun x => dslope f 0 x - dslope g 0 x := by
    funext x
    by_cases hx : x = 0
    · subst x
      simp only [dslope_same, deriv_fun_sub hfd hgd]
    · simp only [dslope_of_ne _ hx, slope_def_module, sub_zero, smul_sub]
      abel
  unfold localPrincipalValue
  rw [he, intervalIntegral.integral_sub (localPrincipalValue_integrable hR hfc hfd)
    (localPrincipalValue_integrable hR hgc hgd)]

/-- The PV term is the difference of the numerator-weighted test
functions; the shell delta term contains their sum. -/
theorem local_numerator_jump [CompleteSpace E] {R : ℝ} (hR : 0 < R) {f g : ℝ → E}
    (hfc : ContinuousOn f (Icc (-R) R)) (hfd : DifferentiableAt ℝ f 0)
    (hgc : ContinuousOn g (Icc (-R) R)) (hgd : DifferentiableAt ℝ g 0) :
    Tendsto (fun ε : ℝ => localResolventPair R 1 ε f - localResolventPair R (-1) ε g)
      (𝓝[>] 0) (𝓝 (localPrincipalValue R (fun x => f x - g x) -
        (Complex.I * (Real.pi : ℂ)) • (f 0 + g 0))) := by
  have ht := (local_sokhotski_plemelj hR (by norm_num : (1 : ℝ)^2 = 1) hfc hfd).sub
    (local_sokhotski_plemelj hR (by norm_num : (-1 : ℝ)^2 = 1) hgc hgd)
  rw [localPrincipalValue_sub hR hfc hfd hgc hgd]
  convert ht using 1
  simp only [one_mul, neg_one_mul, Complex.ofReal_neg, mul_neg, neg_smul, smul_add]
  abel

theorem local_weighted_pole_jump [CompleteSpace E] {R : ℝ} (hR : 0 < R) {f : ℝ → E}
    (hfc : ContinuousOn f (Icc (-R) R)) (hfd : DifferentiableAt ℝ f 0) :
    Tendsto (fun ε : ℝ => localResolventPair R 1 ε f - localResolventPair R (-1) ε f)
      (𝓝[>] 0) (𝓝 ((-2 * Real.pi * Complex.I : ℂ) • f 0)) := by
  have ht := local_numerator_jump hR hfc hfd hfc hfd
  rw [localPrincipalValue_sub hR hfc hfd hfc hfd, sub_self, zero_sub, smul_add,
    ← add_smul, ← neg_smul] at ht
  convert ht using 1
  congr 2
  ring

theorem local_numerator_jump_with_test {R : ℝ} (hR : 0 < R) {f g ψ : ℝ → ℂ}
    (hfc : ContinuousOn f (Icc (-R) R)) (hfd : DifferentiableAt ℝ f 0)
    (hgc : ContinuousOn g (Icc (-R) R)) (hgd : DifferentiableAt ℝ g 0)
    (hψc : ContinuousOn ψ (Icc (-R) R)) (hψd : DifferentiableAt ℝ ψ 0) :
    Tendsto (fun ε : ℝ =>
      localResolventPair R 1 ε (fun x => f x * ψ x) -
      localResolventPair R (-1) ε (fun x => g x * ψ x))
      (𝓝[>] 0) (𝓝 (localPrincipalValue R (fun x => (f x - g x) * ψ x) -
        Complex.I * Real.pi * (f 0 + g 0) * ψ 0)) := by
  have ht := local_numerator_jump hR (hfc.mul hψc) (hfd.mul hψd)
    (hgc.mul hψc) (hgd.mul hψd)
  simpa only [sub_mul, smul_eq_mul, ← add_mul, mul_assoc] using ht

def localDirectedResolventPair (R η ε : ℝ) (f : ℝ → ℂ) : Carrier.Algebra :=
  Carrier.directedEmbedding (localResolventPair R η ε f)

/-- The complete scalar jump is transported; both carrier characters
are retained, including for genuinely complex numerators. -/
theorem local_directed_numerator_jump {R : ℝ} (hR : 0 < R) {f g : ℝ → ℂ}
    (hfc : ContinuousOn f (Icc (-R) R)) (hfd : DifferentiableAt ℝ f 0)
    (hgc : ContinuousOn g (Icc (-R) R)) (hgd : DifferentiableAt ℝ g 0) :
    Tendsto (fun ε : ℝ => localDirectedResolventPair R 1 ε f -
      localDirectedResolventPair R (-1) ε g) (𝓝[>] 0)
      (𝓝 (Carrier.directedEmbedding (localPrincipalValue R (fun x => f x - g x) -
        Complex.I * Real.pi * (f 0 + g 0)))) := by
  have ht := (directedEmbedding_continuous.tendsto _).comp
    (local_numerator_jump hR hfc hfd hgc hgd)
  simpa only [localDirectedResolventPair, Function.comp_def, map_sub, smul_eq_mul] using ht

theorem local_directed_weighted_pole_jump {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hfc : ContinuousOn f (Icc (-R) R)) (hfd : DifferentiableAt ℝ f 0) :
    Tendsto (fun ε : ℝ => localDirectedResolventPair R 1 ε f -
      localDirectedResolventPair R (-1) ε f) (𝓝[>] 0)
      (𝓝 (Carrier.directedEmbedding ((-2 * Real.pi * Complex.I : ℂ) * f 0))) := by
  have ht := (directedEmbedding_continuous.tendsto _).comp
    (local_weighted_pole_jump hR hfc hfd)
  simpa only [localDirectedResolventPair, Function.comp_def, map_sub, smul_eq_mul] using ht

/-- The fixed-carrier numerator turns the imaginary delta coefficient
into the real signed delta weight; its PV contribution keeps the mode
orientation and the complete directed embedding. -/
theorem local_fixed_carrier_pv_delta {R η σs : ℝ} (hR : 0 < R)
    (hη : η ^ 2 = 1) {φ : ℝ → ℂ}
    (hc : ContinuousOn φ (Icc (-R) R)) (hd : DifferentiableAt ℝ φ 0) :
    Tendsto (fun ε : ℝ => completeDirectedLine η σs (localResolventPair R η ε φ))
      (𝓝[>] 0) (𝓝 (Carrier.directedEmbedding
        ((σs * Real.pi : ℝ) * φ 0 + Complex.I * (η * σs : ℝ) * localPrincipalValue R φ))) := by
  have ht := fixed_carrier_boundary_transport (local_sokhotski_plemelj hR hη hc hd) η σs
  have hηc : (η : ℂ) ^ 2 = 1 := by exact_mod_cast hη
  have he : Complex.I * (η * σs : ℝ) *
      (localPrincipalValue R φ - (Complex.I * (η * Real.pi : ℝ)) • φ 0) =
      (σs * Real.pi : ℝ) * φ 0 + Complex.I * (η * σs : ℝ) * localPrincipalValue R φ := by
    simp only [smul_eq_mul]
    push_cast
    calc
      _ = (η : ℂ)^2 * σs * Real.pi * φ 0 +
          Complex.I * (η * σs) * localPrincipalValue R φ := by
        ring_nf
        simp only [Complex.I_sq]
        ring
      _ = _ := by rw [hηc, one_mul]
  rwa [he] at ht

end UV
