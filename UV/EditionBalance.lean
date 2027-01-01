import UV.GrassmannBerezinIntegral
import UV.CompletionDiracArrowSources

/-! Complement the balanced probe minors by all unequal probe counts.
After retaining any chosen variables, every term in either quadratic
action has one bar and one column. A reciprocal change of basis therefore
fixes the whole exponential, whereas an unbalanced top form scales. -/
noncomputable section
namespace UV.EditionProbe
open Matrix

variable {m n : ℕ}

def rectangular (A : Matrix (Fin m) (Fin n) ℂ) : ExteriorAlgebra ℂ (Fin (m+n) → ℂ) :=
  ∑ i : Fin m, ∑ j : Fin n, A i j •
    (ExteriorAlgebra.ι ℂ (Pi.single (finSumFinEquiv (Sum.inl i) : Fin (m+n)) (1:ℂ)) *
     ExteriorAlgebra.ι ℂ (Pi.single (finSumFinEquiv (Sum.inr j) : Fin (m+n)) (1:ℂ)))

/-- For the left side of (3.6), m and n each include the same internal
dimension. For the external exponential they count only the selected
probes. A vanishing top form is independent of the ordering sign. -/
theorem unbalanced (A : Matrix (Fin m) (Fin n) ℂ) (h : m ≠ n) :
    berezinIntegral ℂ (m+n) (IsNilpotent.exp (rectangular A)) = 0 := by
  let w : Fin (m+n) → ℂ := fun i =>
    Sum.elim (fun _ : Fin m => (2:ℂ)) (fun _ : Fin n => (2:ℂ)⁻¹) (finSumFinEquiv.symm i)
  let T := ExteriorAlgebra.map (Matrix.toLin' (diagonal w))
  have gen (k : Fin (m+n)) : T (ExteriorAlgebra.ι ℂ (Pi.single k 1)) =
      w k • ExteriorAlgebra.ι ℂ (Pi.single k 1) := by
    rw [←map_smul]
    simp only [T,ExteriorAlgebra.map_apply_ι,toLin'_apply,diagonal_mulVec_single]
    rw [← Pi.single_smul',smul_eq_mul]
  have fix : T (rectangular A) = rectangular A := by
    simp only [rectangular,map_sum,map_smul,map_mul,gen,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp [w]
  have det : (diagonal w).det ≠ 1 := by
    rw [det_diagonal,← Fintype.prod_equiv (finSumFinEquiv : Fin m ⊕ Fin n ≃ _)
      (fun i => w (finSumFinEquiv i)) w (fun _ => rfl), Fintype.prod_sum_type]
    simp only [w,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,inv_pow,←div_eq_mul_inv]
    intro e
    have e' := (div_eq_one_iff_eq (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0))).mp e
    have z : (2:ℝ)^m = 2^n := by exact_mod_cast e'
    exact h ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective z)
  have a : T (IsNilpotent.exp (rectangular A)) = IsNilpotent.exp (rectangular A) := by
    simp only [IsNilpotent.exp,map_sum,map_rat_smul,map_pow,fix]
  have b := berezin_integral_matrix_substitution ℂ (m+n) (diagonal w) (IsNilpotent.exp (rectangular A))
  rw [a] at b
  by_contra ne
  exact det (mul_right_cancel₀ ne (b.symm.trans (one_mul _).symm))

end UV.EditionProbe
