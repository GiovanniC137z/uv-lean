import UV.CompletionDiracArrowSources

/-! The probe identity on a finite sector-plane regulator. A Grassmann
generating function is compared on every ordered pair of lists of
independent external probes, including the empty lists. The orientation is
the interleaved bar/column convention of the charged Gaussian. -/
noncomputable section
open Matrix UV.DiracArrow

namespace UV.EditionProbe

abbrev Spin (K : Type*) := K × Fin 4

variable {K P : Type*} [Fintype K] [DecidableEq K] [Fintype P]

/-- The top coefficient of the actual exterior exponential after the
two lists of source generators have been selected. -/
def coefficient (D : Matrix (Spin K) (Spin K) ℂ) (T : Matrix P (Spin K) ℂ)
    {n : ℕ} (L : Matrix (Fin n) P ℂ) (R : Matrix P (Fin n) ℂ) : ℂ :=
  SectorPlane.orderedBerezinIntegral (Fintype.card (Spin K ⊕ Fin n))
    (ownerReindex (Fintype.equivFin (Spin K ⊕ Fin n)).symm
      (IsNilpotent.exp (-euclideanSourceAction (Spin K) (Fin n)
        (quadraticAction (Spin K) (ownerGamma5 K * D))
        (ownerGamma5 K * (Tᴴ * R)) (L * T))))

/-- No inversion assumption is needed on the readout or the kinetic
operator to extract the vacuum term. -/
theorem empty (D : Matrix (Spin K) (Spin K) ℂ) (T : Matrix P (Spin K) ℂ) :
    coefficient D T (n := 0) 0 0 = D.det := by
  rw [coefficient, euclidean_source_bordered_gaussian, ChargedDirichlet.finite_berezin_eq_det]
  simp [Matrix.det_fromBlocks_zero₂₁]

/-- Equation (3.6) coefficient by coefficient. Both sides are evaluated
by Berezin projection of nilpotent exponentials. The same readout and
its adjoint act on opposite slots. The normalization uses the zero-field
vacuum even when the readout depends on the background. -/
theorem normalized (D D₀ : Matrix (Spin K) (Spin K) ℂ)
    (h : IsUnit D) (h₀ : IsUnit D₀) (T T₀ : Matrix P (Spin K) ℂ)
    {n : ℕ} (L : Matrix (Fin n) P ℂ) (R : Matrix P (Fin n) ℂ) :
    coefficient D₀ T₀ (n := 0) 0 0 ≠ 0 ∧
    coefficient D T L R / coefficient D₀ T₀ (n := 0) 0 0 =
      D.det / D₀.det * SectorPlane.orderedBerezinIntegral n
        (IsNilpotent.exp (quadraticAction (Fin n) (L * (T * D⁻¹ * Tᴴ) * R))) := by
  letI := h.invertible
  rw [empty, coefficient, euclidean_source_bordered_gaussian,
    ChargedDirichlet.finite_berezin_eq_det, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, ordered_berezin_exp_quadratic]
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp h₀).ne_zero, ?_⟩
  simp only [Matrix.neg_mul, zero_sub, neg_neg, Matrix.mul_assoc]
  ring

end UV.EditionProbe
