import UV.CanonicalBVNilpotence
import UV.ContinuumLegendreWeak

/-! Nilpotence of the full weak-continuum canonical BV Hamiltonian.
The canonical bracket density supplies its odd derivation laws.  The
smeared coordinate rules and graded mixed partials then differentiate the
master identity to prove its square zero on generators and their admitted
completion.  No finite spacetime or species-index truncation is made. -/

noncomputable section
open MeasureTheory

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] {σ : GradingInvolution A}

theorem right_graded_derivative_parity {p : Bool} (D : GradedDerivative σ p)
    {Γ : A} (hΓ : σ.parity Γ = Γ) :
    σ.parity (rightGradedDerivative D Γ) = koszulSign p • rightGradedDerivative D Γ := by
  have h := gradedDerivative_homogeneous_value (p := false) D
    (by simpa [koszulSign] using hΓ)
  rw [rightGradedDerivative_of_even D hΓ, map_smul]
  simp only [Bool.xor_false] at h
  rw [h]

theorem canonical_hamiltonian_density_leibniz
    (hA : SupercommutativeGrading σ) {p : Bool}
    (d : GradedDerivative σ p) (da : GradedDerivative σ (!p))
    (Γ F G : A) (hΓ : σ.parity Γ = Γ) :
    canonicalBracketDensity d da Γ (F * G) =
      canonicalBracketDensity d da Γ F * G + σ.parity F * canonicalBracketDensity d da Γ G := by
  have hd : σ.parity (rightGradedDerivative d Γ) =
      koszulSign (!(!p)) • rightGradedDerivative d Γ := by
    simpa only [Bool.not_not] using right_graded_derivative_parity d hΓ
  have ha := right_graded_derivative_parity da hΓ
  unfold canonicalBracketDensity
  rw [odd_coefficient_derivative_leibniz hA da _ hd,
    odd_coefficient_derivative_leibniz hA d _ ha]
  noncomm_ring

theorem canonical_hamiltonian_density_homogeneous {p : Bool}
    (d : GradedDerivative σ p) (da : GradedDerivative σ (!p))
    (Γ F : A) (hΓ : σ.parity Γ = Γ) :
    canonicalBracketDensity d da Γ (σ.parity F) = -σ.parity (canonicalBracketDensity d da Γ F) := by
  have hd : σ.parity (rightGradedDerivative d Γ) =
      koszulSign (!(!p)) • rightGradedDerivative d Γ := by
    simpa only [Bool.not_not] using right_graded_derivative_parity d hΓ
  have ha := right_graded_derivative_parity da hΓ
  unfold canonicalBracketDensity
  rw [odd_coefficient_derivative_homogeneous da _ hd,
    odd_coefficient_derivative_homogeneous d _ ha, map_sub]
  abel

section Continuum

variable {X : Type*} [MeasurableSpace X]
  [Algebra ℝ A] [TopologicalSpace A] [SeparatingDual ℝ A] [IsTopologicalRing A]

/-- A linear realization of the admitted canonical weak integral inherits
its odd derivation laws from that actual integral.  The realization is not
assumed nilpotent and is not assumed to satisfy a Jacobi identity. -/
def continuumCanonicalHamiltonianDerivative
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (Γ : A) (hΓ : σ.parity Γ = Γ)
    (H : A →ₗ[ℚ] A)
    (hH : ∀ F, H F = continuumCanonicalBracket μ ε d da Γ F)
    (Lσ : A →L[ℝ] A) (hLσ : ∀ F, Lσ F = σ.parity F)
    (hI : ∀ F, WeakIntegrable μ (fun x => canonicalBracketDensity (d x) (da x) Γ F)) :
    GradedDerivative σ true where
  d := H
  leibniz F G := by
    simp only [hH, ite_true, continuumCanonicalBracket]
    have he : (fun x => canonicalBracketDensity (d x) (da x) Γ (F * G)) =
        fun x => canonicalBracketDensity (d x) (da x) Γ F * G +
          σ.parity F * canonicalBracketDensity (d x) (da x) Γ G := by
      funext x
      exact canonical_hamiltonian_density_leibniz hA (d x) (da x) Γ F G hΓ
    rw [he, weakIntegral_add ((hI F).mul_const' G) ((hI G).const_mul' (σ.parity F)),
      weakIntegral_mul_const' (hI F), weakIntegral_const_mul' (hI G)]
  homogeneous F := by
    simp only [hH, koszulSign, ite_true, neg_one_smul, continuumCanonicalBracket]
    have he : (fun x => canonicalBracketDensity (d x) (da x) Γ (σ.parity F)) =
        fun x => -σ.parity (canonicalBracketDensity (d x) (da x) Γ F) := by
      funext x
      exact canonical_hamiltonian_density_homogeneous (d x) (da x) Γ F hΓ
    have hσI : WeakIntegrable μ (fun x => σ.parity (canonicalBracketDensity (d x) (da x) Γ F)) := by
      simpa only [hLσ] using (hI F).map Lσ
    rw [he, weakIntegral_neg hσI, weakIntegral_parity μ σ Lσ hLσ (hI F)]

omit [IsTopologicalRing A] in
theorem continuum_even_derivative_canonical_master
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ false)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (hcomm : ∀ x f, D.d ((d x).d f) = (d x).d (D.d f))
    (hcommstar : ∀ x f, D.d ((da x).d f) = (da x).d (D.d f))
    {Γ : A} (hΓ : σ.parity Γ = Γ)
    (hI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (da x).d Γ)) :
    D.d ((1 / 2 : ℚ) • continuumCanonicalBracket μ ε d da Γ Γ) =
      continuumCanonicalBracket μ ε d da Γ (D.d Γ) := by
  rw [continuum_canonical_half_master μ ε d da hA hΓ hI,
    weakIntegral_gradedDerivative μ D LD hLD hI]
  apply weakIntegral_congr
  intro x
  exact even_derivative_canonical_master_density hA D (d x) (da x)
    (hcomm x) (hcommstar x) hΓ

omit [IsTopologicalRing A] in
theorem continuum_master_derivative_zero
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) {p : Bool} (D : GradedDerivative σ p)
    (LD : A →L[ℝ] A) (hLD : ∀ f, LD f = D.d f)
    (hcomm : ∀ x f, D.d ((d x).d f) = koszulSign (p && ε x) • (d x).d (D.d f))
    (hcommstar : ∀ x f, D.d ((da x).d f) = koszulSign (p && !(ε x)) • (da x).d (D.d f))
    {Γ : A} (hΓ : σ.parity Γ = Γ)
    (hI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (da x).d Γ))
    (hInsertion : WeakIntegrable μ (fun x => canonicalBracketDensity (d x) (da x) Γ (D.d Γ)))
    (hmaster : continuumCanonicalBracket μ ε d da Γ Γ = 0) :
    continuumCanonicalBracket μ ε d da Γ (D.d Γ) = 0 := by
  cases p
  · have hd (x) (f) : D.d ((d x).d f) = (d x).d (D.d f) := by
      simpa [koszulSign] using hcomm x f
    have ha (x) (f) : D.d ((da x).d f) = (da x).d (D.d f) := by
      simpa [koszulSign] using hcommstar x f
    have h := continuum_even_derivative_canonical_master μ ε d da hA D LD hLD hd ha hΓ hI
    rw [hmaster, smul_zero, map_zero] at h
    exact h.symm
  · have hd (x) (f) : D.d ((d x).d f) = koszulSign (ε x) • (d x).d (D.d f) := by
      simpa using hcomm x f
    have ha (x) (f) : D.d ((da x).d f) = koszulSign (!(ε x)) • (da x).d (D.d f) := by
      simpa using hcommstar x f
    have h := continuum_odd_derivative_canonical_master μ ε d da hA D LD hLD
      hd ha hΓ hI hInsertion
    rw [hmaster, smul_zero, map_zero, eq_comm, neg_eq_zero] at h
    exact h

/-- Full B_Σ²=0 on the common weak-continuum completion.  Smeared
canonical coordinates have their usual Hamiltonian evaluation, and their
conjugate coordinate derivatives supercommute with the bracket densities.
The master equation then proves the square zero, rather than assuming it. -/
theorem continuum_linearized_BV_nilpotent
    [T2Space A]
    (μ : Measure X) (ε : X → Bool)
    (d : ∀ x, GradedDerivative σ (ε x))
    (da : ∀ x, GradedDerivative σ (!(ε x)))
    (hA : SupercommutativeGrading σ) (Γ : A) (hΓ : σ.parity Γ = Γ)
    (H : A →ₗ[ℚ] A) (hH : ∀ F, H F = continuumCanonicalBracket μ ε d da Γ F)
    (Lσ : A →L[ℝ] A) (hLσ : ∀ F, Lσ F = σ.parity F)
    (hI : ∀ F, WeakIntegrable μ (fun x => canonicalBracketDensity (d x) (da x) Γ F))
    (hhalfI : WeakIntegrable μ (fun x => rightGradedDerivative (d x) Γ * (da x).d Γ))
    (hmaster : continuumCanonicalBracket μ ε d da Γ Γ = 0)
    (generators : Set A) (hdense : Dense (Algebra.adjoin ℚ generators : Set A))
    (parity : generators → Bool) (weight : generators → ℚ)
    (conjugateD : ∀ g, GradedDerivative σ (parity g))
    (conjugateL : generators → A →L[ℝ] A)
    (hconjugateL : ∀ g f, conjugateL g f = (conjugateD g).d f)
    (hcoordinate : ∀ g : generators, H g = weight g • (conjugateD g).d Γ)
    (hcomm : ∀ g x f, (conjugateD g).d ((d x).d f) =
      koszulSign (parity g && ε x) • (d x).d ((conjugateD g).d f))
    (hcommstar : ∀ g x f, (conjugateD g).d ((da x).d f) =
      koszulSign (parity g && !(ε x)) • (da x).d ((conjugateD g).d f))
    (hcontinuous : Continuous H) (F : A) :
    continuumCanonicalBracket μ ε d da Γ (continuumCanonicalBracket μ ε d da Γ F) = 0 := by
  let Q := continuumCanonicalHamiltonianDerivative μ ε d da hA Γ hΓ H hH Lσ hLσ hI
  have hgenerators : ∀ g ∈ generators, Q.d (Q.d g) = 0 := by
    intro g hg
    let g' : generators := ⟨g, hg⟩
    change H (H g) = 0
    rw [hcoordinate g', map_smul, hH,
      continuum_master_derivative_zero μ ε d da hA (conjugateD g') (conjugateL g')
        (hconjugateL g') (hcomm g') (hcommstar g') hΓ hhalfI
        (hI ((conjugateD g').d Γ)) hmaster, smul_zero]
  have hz := brst_generator_nilpotence_extends_to_completion Q generators hgenerators
    hdense hcontinuous F
  change H (H F) = 0 at hz
  simpa only [hH] using hz

end Continuum

end UV
