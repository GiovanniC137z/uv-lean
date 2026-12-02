import UV.ScalarTube
import UV.MassiveNeighbourhood

/-! The original two-line massive tube admits every finite polynomial in
loop momentum with holomorphic external coefficients. The proof constructs
an actual common polynomial-exponential majorant on each compact subset. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace UV

def polynomialScalarTubeIntegrand {Γ : Type*} [Fintype Γ]
    (γ : Γ → (Fin 1 × Fin 4) → ℕ) (c : Γ → TubeMomentum → ℂ)
    (a M m : ℝ) (P : TubeMomentum) (k : ScalarMomentum) : ℂ :=
  massivePolynomial γ c (fun _ : Fin 1 => k) P * scalarTubeIntegrand a M m P k

theorem polynomialScalarTubeIntegrand_measurable {Γ : Type*} [Fintype Γ]
    (γ : Γ → (Fin 1 × Fin 4) → ℕ) (c : Γ → TubeMomentum → ℂ)
    (a M m : ℝ) (P : TubeMomentum) :
    Measurable (polynomialScalarTubeIntegrand γ c a M m P) := by
  unfold polynomialScalarTubeIntegrand
  apply Measurable.mul _ (scalarTubeIntegrand_measurable a M m P)
  unfold massivePolynomial massiveMonomial
  fun_prop

theorem polynomialScalarTubeIntegrand_differentiableOn {Γ : Type*} [Fintype Γ]
    (γ : Γ → (Fin 1 × Fin 4) → ℕ) (c : Γ → TubeMomentum → ℂ)
    {M m : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hc : ∀ g, DifferentiableOn ℂ (c g) (scalarMomentumTube m M))
    (a : ℝ) (k : ScalarMomentum) :
    DifferentiableOn ℂ (fun P => polynomialScalarTubeIntegrand γ c a M m P k)
      (scalarMomentumTube m M) := by
  unfold polynomialScalarTubeIntegrand massivePolynomial
  apply DifferentiableOn.mul _ (scalarTubeIntegrand_differentiableOn hm hM k)
  exact DifferentiableOn.fun_sum (fun g _ => (hc g).mul_const _)

theorem polynomialScalarTube_compact_majorant {Γ : Type*} [Fintype Γ]
    (γ : Γ → (Fin 1 × Fin 4) → ℕ) (c : Γ → TubeMomentum → ℂ)
    {D : ℕ} (hγ : ∀ g, ∑ v, γ g v ≤ D)
    {a M m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : 0 < M)
    (hc : ∀ g, ContinuousOn (c g) (scalarMomentumTube m M))
    {K : Set TubeMomentum} (hK : IsCompact K) (hKsub : K ⊆ scalarMomentumTube m M) :
    ∃ W : ScalarMomentum → ℝ, Integrable W ∧
      ∀ P ∈ K, ∀ k, ‖polynomialScalarTubeIntegrand γ c a M m P k‖ ≤ W k := by
  classical
  by_cases hne : K.Nonempty
  · obtain ⟨P0, hP0, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_norm.comp tubeImag_continuous).continuousOn
    let d := ‖tubeImag P0‖
    have hd : 0 ≤ d := norm_nonneg _
    have hdlt : d < 2 * min m M := hKsub hP0
    obtain ⟨B, hB, hcoeff⟩ := massive_compact_coefficient_bound hK c
      (fun g => (hc g).mono hKsub)
    let C : ℝ := Fintype.card Γ * B
    refine ⟨fun k => C * (1 + ‖k‖^D) * scalarTubeEnvelope a M m d k, ?_, ?_⟩
    · have hi := (integrable_polynomial_exp (E := ScalarMomentum) (μ := volume)
        (by positivity : 0 < 2 * a) D).const_mul
        (C * Real.exp (2 * a * M) / (m^2 - d^2/4)^2)
      convert hi using 1
      funext k
      unfold scalarTubeEnvelope
      rw [show -2*a*‖k‖ = -(2*a*‖k‖) by ring]
      ring
    · intro P hP k
      have hp := massivePolynomial_norm_bound γ c hγ hB hcoeff hP (fun _ : Fin 1 => k)
      simp only [pi_norm_const] at hp
      rw [polynomialScalarTubeIntegrand, norm_mul]
      exact mul_le_mul hp
        (scalarTubeIntegrand_norm_bound ha hm hM hd hdlt (hmax hP) k)
        (norm_nonneg _) (by dsimp [C]; positivity)
  · refine ⟨fun _ => 0, integrable_zero _ _ _, ?_⟩
    intro P hP
    exact (hne ⟨P, hP⟩).elim

/-- No narrower complex domain is introduced by a polynomial numerator. -/
theorem polynomialScalarTube_holomorphic {Γ : Type*} [Fintype Γ]
    (γ : Γ → (Fin 1 × Fin 4) → ℕ) (c : Γ → TubeMomentum → ℂ)
    {D : ℕ} (hγ : ∀ g, ∑ v, γ g v ≤ D)
    {a M m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : 0 < M)
    (hc : ∀ g, DifferentiableOn ℂ (c g) (scalarMomentumTube m M)) :
    DifferentiableOn ℂ (fun P => (((2 * Real.pi)^(-4 : ℤ) : ℝ) : ℂ) *
      ∫ k, polynomialScalarTubeIntegrand γ c a M m P k) (scalarMomentumTube m M) := by
  have hi : DifferentiableOn ℂ (fun P =>
      ∫ k, polynomialScalarTubeIntegrand γ c a M m P k) (scalarMomentumTube m M) := by
    apply holomorphy_from_compact_graph_majorants (scalarMomentumTube_isOpen m M)
      (fun P _ => (polynomialScalarTubeIntegrand_measurable γ c a M m P).aestronglyMeasurable)
      (Eventually.of_forall (polynomialScalarTubeIntegrand_differentiableOn γ c hm hM hc a))
    intro K hK hKs
    obtain ⟨W, hi, hb⟩ := polynomialScalarTube_compact_majorant γ c hγ ha hm hM
      (fun g => (hc g).continuousOn) hK hKs
    exact ⟨W, hi, Eventually.of_forall (fun k P hP => hb P hP k)⟩
  exact hi.const_mul _

theorem polynomialScalarTube_integrable {Γ : Type*} [Fintype Γ]
    (γ : Γ → (Fin 1 × Fin 4) → ℕ) (c : Γ → TubeMomentum → ℂ)
    {D : ℕ} (hγ : ∀ g, ∑ v, γ g v ≤ D)
    {a M m : ℝ} (ha : 0 < a) (hm : 0 < m) (hM : 0 < M)
    (hc : ∀ g, ContinuousOn (c g) (scalarMomentumTube m M))
    {P : TubeMomentum} (hP : P ∈ scalarMomentumTube m M) :
    Integrable (polynomialScalarTubeIntegrand γ c a M m P) := by
  obtain ⟨W, hi, hb⟩ := polynomialScalarTube_compact_majorant γ c hγ ha hm hM hc
    (isCompact_singleton (x := P)) (singleton_subset_iff.mpr hP)
  exact hi.mono' (polynomialScalarTubeIntegrand_measurable γ c a M m P).aestronglyMeasurable
    (Eventually.of_forall (hb P (mem_singleton P)))

end UV
