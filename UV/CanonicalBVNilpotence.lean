import UV.ClassicalBVIdentity
import UV.ContinuumNielsenCoefficient
import UV.ConcreteGaugeBRST

/-! Nilpotence of the actual linearized canonical BV operator.  Its odd
Leibniz law is constructed from the coordinate derivatives.  Differentiated
master equations make its square zero on all canonical generators, and
that conclusion extends to the generated algebra and its admitted
continuous completion.  No Jacobi or nilpotence conclusion is assumed. -/

noncomputable section
open scoped BigOperators

namespace UV

variable {A : Type*} [Ring A] [Algebra ℚ A] {σ : GradingInvolution A}

theorem odd_coefficient_derivative_leibniz (hA : SupercommutativeGrading σ)
    {p : Bool} (D : GradedDerivative σ p) (v : A)
    (hv : σ.parity v = koszulSign (!p) • v) (x y : A) :
    v * D.d (x * y) = (v * D.d x) * y + σ.parity x * (v * D.d y) := by
  rw [D.leibniz, mul_add, ← mul_assoc, ← mul_assoc v, ← mul_assoc (σ.parity x)]
  congr 1
  congr 1
  cases p
  · simpa only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true] using
      hA.commute true v hv x
  · simpa only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] using
      hA.commute false v hv (σ.parity x)

theorem odd_coefficient_derivative_homogeneous
    {p : Bool} (D : GradedDerivative σ p) (v : A)
    (hv : σ.parity v = koszulSign (!p) • v) (x : A) :
    v * D.d (σ.parity x) = -σ.parity (v * D.d x) := by
  rw [D.homogeneous, map_mul, hv, koszulSign_not, neg_smul,
    neg_mul, neg_neg, smul_mul_assoc, mul_smul_comm]

theorem even_derivative_canonical_master_density
    (hA : SupercommutativeGrading σ) {p : Bool}
    (D : GradedDerivative σ false)
    (d : GradedDerivative σ p) (dstar : GradedDerivative σ (!p))
    (hcomm : ∀ x, D.d (d.d x) = d.d (D.d x))
    (hcommstar : ∀ x, D.d (dstar.d x) = dstar.d (D.d x))
    {Γ : A} (hΓ : σ.parity Γ = Γ) :
    D.d (rightGradedDerivative d Γ * dstar.d Γ) =
      canonicalBracketDensity d dstar Γ (D.d Γ) := by
  simp only [canonicalBracketDensity, rightGradedDerivative_of_even _ hΓ]
  rw [smul_mul_assoc, map_smul, D.leibniz, if_neg Bool.false_ne_true, hcomm, hcommstar]
  have hDG := gradedDerivative_homogeneous_value (p := false) D
    (by simpa [koszulSign] using hΓ)
  have hDF := gradedDerivative_homogeneous_value (p := false) d
    (by simpa [koszulSign] using hDG)
  have ha := gradedDerivative_homogeneous_value (p := false) dstar
    (by simpa [koszulSign] using hΓ)
  cases p
  · simp [koszulSign] at ha hDF ⊢
    have hc := hA.commute false (d.d (D.d Γ)) (by simpa [koszulSign] using hDF) (dstar.d Γ)
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hc]
    abel
  · simp [koszulSign] at ha hDF ⊢
    have hc := hA.commute false (dstar.d Γ) (by simpa [koszulSign] using ha) (d.d (D.d Γ))
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hc]
    abel

section Finite

variable {I : Type*} [Fintype I] [DecidableEq I] {ε : I → Bool}

def canonicalHamiltonianMap
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε)) (Γ : A) : A →ₗ[ℚ] A :=
  ∑ i, ((LinearMap.mulLeft ℚ (rightGradedDerivative (c.coordD (Sum.inl i)) Γ)).comp
      (c.coordD (Sum.inr i)).d -
    (LinearMap.mulLeft ℚ (rightGradedDerivative (c.coordD (Sum.inr i)) Γ)).comp
      (c.coordD (Sum.inl i)).d)

theorem canonicalHamiltonianMap_apply
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε)) (Γ F : A) :
    canonicalHamiltonianMap c Γ F = canonicalAntibracket c Γ F := by
  simp [canonicalHamiltonianMap, canonicalAntibracket]

theorem right_coordinate_derivative_parity
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    {Γ : A} (hΓ : σ.parity Γ = Γ) (i : I ⊕ I) :
    σ.parity (rightGradedDerivative (c.coordD i) Γ) =
      koszulSign (bvCoordinateParity ε i) • rightGradedDerivative (c.coordD i) Γ := by
  have hd := gradedDerivative_homogeneous_value (p := false) (c.coordD i)
    (by simpa [koszulSign] using hΓ)
  simp only [Bool.xor_false, rightGradedDerivative_of_even _ hΓ, map_smul] at hd ⊢
  rw [hd]

/-- The actual bracket with an even action is an odd derivation; this
property is proved rather than packaged as a hypothesis. -/
def canonicalHamiltonianDerivative
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (Γ : A) (hΓ : σ.parity Γ = Γ) :
    GradedDerivative σ true where
  d := canonicalHamiltonianMap c Γ
  leibniz x y := by
    simp only [canonicalHamiltonianMap_apply, canonicalAntibracket,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hf : σ.parity (rightGradedDerivative (c.coordD (Sum.inl i)) Γ) =
        koszulSign (!(bvCoordinateParity ε (Sum.inr i))) •
          rightGradedDerivative (c.coordD (Sum.inl i)) Γ := by
      simpa only [bvCoordinateParity, Sum.elim_inl, Sum.elim_inr, Bool.not_not] using
        right_coordinate_derivative_parity c hΓ (Sum.inl i)
    have ha := right_coordinate_derivative_parity c hΓ (Sum.inr i)
    rw [odd_coefficient_derivative_leibniz hA (c.coordD (Sum.inr i)) _ hf,
      odd_coefficient_derivative_leibniz hA (c.coordD (Sum.inl i)) _ ha]
    noncomm_ring
    abel
  homogeneous x := by
    simp only [canonicalHamiltonianMap_apply, canonicalAntibracket, koszulSign,
      ite_true, neg_one_smul, map_sum, map_sub, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hf : σ.parity (rightGradedDerivative (c.coordD (Sum.inl i)) Γ) =
        koszulSign (!(bvCoordinateParity ε (Sum.inr i))) •
          rightGradedDerivative (c.coordD (Sum.inl i)) Γ := by
      simpa only [bvCoordinateParity, Sum.elim_inl, Sum.elim_inr, Bool.not_not] using
        right_coordinate_derivative_parity c hΓ (Sum.inl i)
    have ha := right_coordinate_derivative_parity c hΓ (Sum.inr i)
    rw [odd_coefficient_derivative_homogeneous (c.coordD (Sum.inr i)) _ hf,
      odd_coefficient_derivative_homogeneous (c.coordD (Sum.inl i)) _ ha]
    abel

theorem even_derivative_canonical_master
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (D : GradedDerivative σ false)
    (hcomm : ∀ j x, D.d ((c.coordD j).d x) = (c.coordD j).d (D.d x))
    {Γ : A} (hΓ : σ.parity Γ = Γ) :
    D.d ((1 / 2 : ℚ) • canonicalAntibracket c Γ Γ) =
      canonicalAntibracket c Γ (D.d Γ) := by
  rw [canonical_antibracket_even c hA hΓ, smul_smul]
  norm_num
  simp only [canonicalAntibracket]
  apply Finset.sum_congr rfl
  intro i _
  exact even_derivative_canonical_master_density hA D
    (c.coordD (Sum.inl i)) (c.coordD (Sum.inr i))
    (hcomm (Sum.inl i)) (hcomm (Sum.inr i)) hΓ

theorem canonical_master_derivative_zero
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) {p : Bool} (D : GradedDerivative σ p)
    (hcomm : ∀ j x, D.d ((c.coordD j).d x) =
      koszulSign (p && bvCoordinateParity ε j) • (c.coordD j).d (D.d x))
    {Γ : A} (hΓ : σ.parity Γ = Γ)
    (hmaster : canonicalAntibracket c Γ Γ = 0) :
    canonicalAntibracket c Γ (D.d Γ) = 0 := by
  cases p
  · have hc (j) (x) : D.d ((c.coordD j).d x) = (c.coordD j).d (D.d x) := by
      simpa [koszulSign] using hcomm j x
    have h := even_derivative_canonical_master c hA D hc hΓ
    rw [hmaster, smul_zero, map_zero] at h
    exact h.symm
  · have hc (j) (x) : D.d ((c.coordD j).d x) =
        koszulSign (bvCoordinateParity ε j) • (c.coordD j).d (D.d x) := by
      simpa using hcomm j x
    have h := odd_derivative_canonical_master c hA D hc hΓ
    rw [hmaster, smul_zero, map_zero, eq_comm, neg_eq_zero] at h
    exact h

theorem canonical_hamiltonian_on_antifield
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (Γ : A) (hΓ : σ.parity Γ = Γ) (i : I) :
    canonicalAntibracket c Γ (c.coord (Sum.inr i)) =
      koszulSign (ε i) • (c.coordD (Sum.inl i)).d Γ := by
  simp only [canonicalAntibracket, c.coordinate, Sum.inr_ne_inl, ite_false,
    mul_zero, sub_zero, Sum.inr.injEq, mul_ite, mul_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact rightGradedDerivative_of_even _ hΓ

theorem canonical_hamiltonian_square_on_coordinates
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (Γ : A) (hΓ : σ.parity Γ = Γ)
    (hcomm : ∀ i j f, (c.coordD i).d ((c.coordD j).d f) =
      koszulSign (bvCoordinateParity ε i && bvCoordinateParity ε j) •
        (c.coordD j).d ((c.coordD i).d f))
    (hmaster : canonicalAntibracket c Γ Γ = 0) (i : I ⊕ I) :
    (canonicalHamiltonianDerivative c hA Γ hΓ).d
      ((canonicalHamiltonianDerivative c hA Γ hΓ).d (c.coord i)) = 0 := by
  change canonicalHamiltonianMap c Γ (canonicalHamiltonianMap c Γ (c.coord i)) = 0
  rw [canonicalHamiltonianMap_apply c Γ (c.coord i)]
  cases i with
  | inl i =>
      rw [canonical_hamiltonian_on_field c Γ hΓ, map_smul,
        canonicalHamiltonianMap_apply, canonical_master_derivative_zero c hA
          (c.coordD (Sum.inr i)) (hcomm (Sum.inr i)) hΓ hmaster, smul_zero]
  | inr i =>
      rw [canonical_hamiltonian_on_antifield c Γ hΓ, map_smul,
        canonicalHamiltonianMap_apply, canonical_master_derivative_zero c hA
          (c.coordD (Sum.inl i)) (hcomm (Sum.inl i)) hΓ hmaster, smul_zero]

/-- This is B_Σ²=0 on the full canonical coordinate algebra, with no
hypothesis that the test functional itself is BRST closed. -/
theorem canonical_linearized_BV_nilpotent
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (Γ : A) (hΓ : σ.parity Γ = Γ)
    (hcomm : ∀ i j f, (c.coordD i).d ((c.coordD j).d f) =
      koszulSign (bvCoordinateParity ε i && bvCoordinateParity ε j) •
        (c.coordD j).d ((c.coordD i).d f))
    (hmaster : canonicalAntibracket c Γ Γ = 0)
    {F : A} (hF : F ∈ Algebra.adjoin ℚ (Set.range c.coord)) :
    canonicalAntibracket c Γ (canonicalAntibracket c Γ F) = 0 := by
  have hz := brst_generator_nilpotence_extends (canonicalHamiltonianDerivative c hA Γ hΓ)
    (Set.range c.coord)
    (by rintro x ⟨i, rfl⟩; exact canonical_hamiltonian_square_on_coordinates c hA Γ hΓ hcomm hmaster i)
    hF
  simpa only [canonicalHamiltonianDerivative, canonicalHamiltonianMap_apply] using hz

theorem canonical_linearized_BV_nilpotent_completed
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (Γ : A) (hΓ : σ.parity Γ = Γ)
    (hcomm : ∀ i j f, (c.coordD i).d ((c.coordD j).d f) =
      koszulSign (bvCoordinateParity ε i && bvCoordinateParity ε j) •
        (c.coordD j).d ((c.coordD i).d f))
    (hmaster : canonicalAntibracket c Γ Γ = 0)
    (hdense : Dense (Algebra.adjoin ℚ (Set.range c.coord) : Set A))
    (hcont : ∀ i, Continuous (c.coordD i).d) (F : A) :
    canonicalAntibracket c Γ (canonicalAntibracket c Γ F) = 0 := by
  have hc : Continuous (canonicalHamiltonianDerivative c hA Γ hΓ).d := by
    change Continuous (canonicalHamiltonianMap c Γ)
    simp only [show (canonicalHamiltonianMap c Γ : A → A) =
      fun f => canonicalAntibracket c Γ f from funext (canonicalHamiltonianMap_apply c Γ)]
    unfold canonicalAntibracket
    fun_prop
  have hz := brst_generator_nilpotence_extends_to_completion
    (canonicalHamiltonianDerivative c hA Γ hΓ) (Set.range c.coord)
    (by rintro x ⟨i, rfl⟩; exact canonical_hamiltonian_square_on_coordinates c hA Γ hΓ hcomm hmaster i)
    hdense hc F
  simpa only [canonicalHamiltonianDerivative, canonicalHamiltonianMap_apply] using hz

end Finite

end UV
