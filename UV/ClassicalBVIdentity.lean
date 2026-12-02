import UV.LegendreBRST

/-! The signed classical BV action generates BRST on the actual canonical
field coordinates.  Its master equation is derived directly from invariant
gauge fixing and nilpotence, rather than from a quantum master-series premise.
-/

noncomputable section
open scoped BigOperators

namespace UV

variable {I A : Type*} [Fintype I] [DecidableEq I]
  [Ring A] [Algebra ℚ A] {σ : GradingInvolution A} {ε : I → Bool}

theorem canonical_hamiltonian_on_field
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (F : A) (hF : σ.parity F = F) (i : I) :
    canonicalAntibracket c F (c.coord (Sum.inl i)) =
      koszulSign (ε i) • (c.coordD (Sum.inr i)).d F := by
  simp only [canonicalAntibracket, c.coordinate, Sum.inl_ne_inr, ite_false,
    mul_zero, Sum.inl.injEq]
  simp only [mul_ite, mul_one, mul_zero, zero_sub]
  rw [Finset.sum_neg_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [rightGradedDerivative_of_even _ hF]
  simp only [bvCoordinateParity, Sum.elim_inr, koszulSign_not, neg_smul, neg_neg]

/-- The actual signed BV expression has the source's generator convention
`s = (Σ,·)` on every field, including odd fields. -/
theorem bvMasterAction_generates_brst
    (s : ClosedBRST σ) (b : BVCoordinates σ ε)
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hfield : ∀ i, c.coord (Sum.inl i) = b.field i)
    (hafD : ∀ i, (c.coordD (Sum.inr i)).d = (b.leftAntifield i).d)
    (S0 Ψ : A) (hSeven : σ.parity S0 = S0) (hΨodd : σ.parity Ψ = -Ψ)
    (hS : ∀ i, (b.leftAntifield i).d S0 = 0)
    (hΨ : ∀ i, (b.leftAntifield i).d (s.derivative.d Ψ) = 0)
    (hvariation : ∀ i j, (b.leftAntifield i).d (s.derivative.d (b.field j)) = 0)
    (i : I) :
    canonicalAntibracket c (bvMasterAction s ε S0 Ψ b.field b.antifield)
      (b.field i) = s.derivative.d (b.field i) := by
  rw [← hfield i, canonical_hamiltonian_on_field c _
    (bvMasterAction_even s b S0 Ψ hSeven hΨodd), hafD]
  rw [bvMasterAction_antifield_derivative s b S0 Ψ hS hΨ hvariation,
    smul_smul, koszulSign_square, one_smul, hfield]

/-- On a generated coordinate algebra the half-master expression equals
the coefficient BRST variation whenever the actual antifield derivative
has the signed BRST value.  The chain rule is a theorem. -/
theorem classical_master_coordinate_variation
    (s : GradedDerivative σ true)
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (F : A)
    (hF : σ.parity F = F)
    (hpoly : F ∈ Algebra.adjoin ℚ (Set.range c.coord))
    (haf : ∀ i, s.d (c.coord (Sum.inr i)) = 0)
    (hafvalue : ∀ i, (c.coordD (Sum.inr i)).d F =
      koszulSign (ε i) • s.d (c.coord (Sum.inl i))) :
    (1 / 2 : ℚ) • canonicalAntibracket c F F = s.d F := by
  have hchain := graded_chain_rule_on_coordinate_algebra c hA
    (AlgHom.id ℚ A) (fun _ => rfl) s hpoly
  simp only [gradedJacobianPullback, AlgHom.id_apply, Fintype.sum_sum_type,
    haf, zero_mul, Finset.sum_const_zero, add_zero] at hchain
  rw [canonical_antibracket_even c hA hF, smul_smul]
  norm_num
  rw [hchain]
  apply Finset.sum_congr rfl
  intro i _
  have hv : s.d (c.coord (Sum.inl i)) =
      koszulSign (ε i) • (c.coordD (Sum.inr i)).d F := by
    rw [hafvalue, smul_smul, koszulSign_square, one_smul]
  rw [rightGradedDerivative_of_even _ hF, hv]
  change (koszulSign (ε i) • (c.coordD (Sum.inl i)).d F) *
      (c.coordD (Sum.inr i)).d F =
    (koszulSign (ε i) • (c.coordD (Sum.inr i)).d F) *
      (c.coordD (Sum.inl i)).d F
  rw [smul_mul_assoc, smul_mul_assoc, even_field_antifield_derivatives_commute c hA hF]

theorem bvMasterAction_classical_master
    (s : ClosedBRST σ) (b : BVCoordinates σ ε)
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ)
    (hfield : ∀ i, c.coord (Sum.inl i) = b.field i)
    (hafield : ∀ i, c.coord (Sum.inr i) = b.antifield i)
    (hafD : ∀ i, (c.coordD (Sum.inr i)).d = (b.leftAntifield i).d)
    (S0 Ψ : A) (hSeven : σ.parity S0 = S0) (hΨodd : σ.parity Ψ = -Ψ)
    (hSinv : s.derivative.d S0 = 0)
    (haf : ∀ i, s.derivative.d (b.antifield i) = 0)
    (hS : ∀ i, (b.leftAntifield i).d S0 = 0)
    (hΨ : ∀ i, (b.leftAntifield i).d (s.derivative.d Ψ) = 0)
    (hvariation : ∀ i j, (b.leftAntifield i).d (s.derivative.d (b.field j)) = 0)
    (hpoly : bvMasterAction s ε S0 Ψ b.field b.antifield ∈
      Algebra.adjoin ℚ (Set.range c.coord)) :
    (1 / 2 : ℚ) • canonicalAntibracket c
      (bvMasterAction s ε S0 Ψ b.field b.antifield)
      (bvMasterAction s ε S0 Ψ b.field b.antifield) = 0 := by
  rw [classical_master_coordinate_variation s.derivative c hA _
    (bvMasterAction_even s b S0 Ψ hSeven hΨodd) hpoly
    (fun i => by rw [hafield, haf])
    (fun i => by
      rw [hafD, hfield]
      exact bvMasterAction_antifield_derivative s b S0 Ψ hS hΨ hvariation i)]
  exact bvMasterAction_brst_invariant s ε S0 Ψ b.field b.antifield hSinv haf

/-- The same coordinate variation identity on an admitted completion.
Continuity and polynomial density replace polynomiality of the action. -/
theorem classical_master_completed_variation
    [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
    (s : GradedDerivative σ true)
    (c : GradedCoordinates (I ⊕ I) A σ (bvCoordinateParity ε))
    (hA : SupercommutativeGrading σ) (F : A)
    (hF : σ.parity F = F) (coefficients : Set A)
    (hcoeff : ∀ r ∈ coefficients, s.d r = 0)
    (hpartial : ∀ i r, r ∈ coefficients → (c.coordD i).d r = 0)
    (hdense : Dense (Algebra.adjoin ℚ (coefficients ∪ Set.range c.coord) : Set A))
    (hs : Continuous s.d) (hcont : ∀ i, Continuous (c.coordD i).d)
    (haf : ∀ i, s.d (c.coord (Sum.inr i)) = 0)
    (hafvalue : ∀ i, (c.coordD (Sum.inr i)).d F =
      koszulSign (ε i) • s.d (c.coord (Sum.inl i))) :
    (1 / 2 : ℚ) • canonicalAntibracket c F F = s.d F := by
  have hchain := graded_chain_rule_on_completion c hA
    (AlgHom.id ℚ A) (fun _ => rfl) s coefficients hcoeff hpartial hdense
    continuous_id hs hcont F
  simp only [gradedJacobianPullback, AlgHom.id_apply, Fintype.sum_sum_type,
    haf, zero_mul, Finset.sum_const_zero, add_zero] at hchain
  rw [canonical_antibracket_even c hA hF, smul_smul]
  norm_num
  rw [hchain]
  apply Finset.sum_congr rfl
  intro i _
  have hv : s.d (c.coord (Sum.inl i)) =
      koszulSign (ε i) • (c.coordD (Sum.inr i)).d F := by
    rw [hafvalue, smul_smul, koszulSign_square, one_smul]
  rw [rightGradedDerivative_of_even _ hF, hv]
  change (koszulSign (ε i) • (c.coordD (Sum.inl i)).d F) *
      (c.coordD (Sum.inr i)).d F =
    (koszulSign (ε i) • (c.coordD (Sum.inr i)).d F) *
      (c.coordD (Sum.inl i)).d F
  rw [smul_mul_assoc, smul_mul_assoc, even_field_antifield_derivatives_commute c hA hF]

end UV
