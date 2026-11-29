import UV.ContinueWilsonVisitContact
import UV.ContinueOmegaResultContact

/-! Arbitrary mixed-direction photon sewings from a positive Hermitian
four-component covariance. Both complete straight marks are kept at their
own axis and may depend on the common history and all photon momenta. -/

noncomputable section
open MeasureTheory Real Finset
open scoped ENNReal ComplexConjugate MatrixOrder Matrix ComplexOrder
namespace UV

private theorem wilson_gram_diagonal (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    ((Aᴴ*A) i i).re = ∑ k, ‖A k i‖^2 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum,Complex.sq_norm]
  apply sum_congr rfl
  intro k _
  change (conj (A k i)*A k i).re = _
  rw [←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]

theorem wilson_mixed_mark_matrix {D : Matrix (Fin 4) (Fin 4) ℂ} (hD : D.PosSemidef)
    (u v : ℂ) (i j : Fin 4) :
    2 * ‖u * D i j * v‖ ≤ ‖u‖^2*(D i i).re + ‖v‖^2*(D j j).re := by
  obtain ⟨A,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  change 2*‖u*(Aᴴ*A) i j*v‖ ≤ ‖u‖^2*((Aᴴ*A) i i).re+‖v‖^2*((Aᴴ*A) j j).re
  rw [wilson_gram_diagonal,wilson_gram_diagonal,Matrix.mul_apply,mul_sum,sum_mul,
    mul_sum,mul_sum,←sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [Matrix.conjTranspose_apply,norm_mul,norm_mul,norm_mul,norm_star]
  nlinarith [sq_nonneg (‖u‖*‖A k i‖-‖v‖*‖A k j‖)]

def wilsonPhotonAxisWeight (D : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℤ) (j : Fin 4) : ℝ≥0∞ :=
  if p=0 then 0 else ENNReal.ofReal ((D p j j).re/(1+(p j:ℝ)^2))

def wilsonPhotonBudget (D : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ) : ℝ≥0∞ :=
  ∑' p, ∑ j, wilsonPhotonAxisWeight D p j

def wilsonMixedPhoton (D : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin 4 → ℤ) (i j : Fin 4) (l r : ℝ) : ℝ≥0∞ :=
  if p=0 then 0 else ENNReal.ofReal ‖wilsonSegmentMark (p i) l * D p i j * wilsonSegmentMark (-(p j)) r‖

theorem wilson_mixed_coefficient_bound {D : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) (p : Fin 4 → ℤ) (i j : Fin 4) {u v : ℂ}
    (hu : ‖u‖^2 ≤ 8/(1+(p i:ℝ)^2)) (hv : ‖v‖^2 ≤ 8/(1+(p j:ℝ)^2)) :
    (if p=0 then 0 else ENNReal.ofReal ‖u*D p i j*v‖) ≤ 8 * ∑ s, wilsonPhotonAxisWeight D p s := by
  by_cases hp : p=0
  · simp [hp]
  let d := fun s : Fin 4 => (D p s s).re
  have hd (s : Fin 4) : 0≤d s := by
    obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hD p hp).nonneg
    dsimp [d]; rw [hA]
    change 0 ≤ ((Aᴴ*A) s s).re
    rw [wilson_gram_diagonal]; exact sum_nonneg fun _ _ => sq_nonneg _
  let B := fun s : Fin 4 => d s/(1+(p s:ℝ)^2)
  have hB (s) : 0≤B s := div_nonneg (hd _) (by positivity)
  have hx := wilson_mixed_mark_matrix (hD p hp) u v i j
  have h₁ := mul_le_mul_of_nonneg_right hu (hd i)
  have h₂ := mul_le_mul_of_nonneg_right hv (hd j)
  have hb (s) : B s ≤ ∑ v, B v := single_le_sum (fun v _ => hB v) (mem_univ s)
  have he (s) : 8/(1+(p s:ℝ)^2)*d s = 8*B s := by dsimp [B]; ring
  rw [he] at h₁ h₂
  simp only [wilsonPhotonAxisWeight,if_neg hp]
  change _ ≤ 8*∑ s, ENNReal.ofReal (B s)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun s _ => hB s),show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  change 2* _ ≤ _ * d i + _ * d j at hx
  linarith [hb i,hb j]

theorem wilson_mixed_line_bound {D : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) (p : Fin 4 → ℤ) (i j : Fin 4)
    {l r : ℝ} (hl : |l|≤2) (hr : |r|≤2) :
    wilsonMixedPhoton D p i j l r ≤ 8 * ∑ s, wilsonPhotonAxisWeight D p s := by
  exact wilson_mixed_coefficient_bound hD p i j (wilson_segment_window hl (p i))
    (by simpa only [Int.cast_neg,neg_sq] using wilson_segment_window hr (-(p j)))

/-- The lengths may depend jointly on every sewn momentum. This gives
a uniform photon majorant before integrating a common visit history. -/
theorem wilson_mixed_photon_product {D : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ p, p ≠ 0 → (D p).PosSemidef) (n : ℕ) (i j : Fin n → Fin 4)
    (l r : (Fin n → (Fin 4 → ℤ)) → Fin n → ℝ)
    (hl : ∀ p a, |l p a|≤2) (hr : ∀ p a, |r p a|≤2) :
    (∑' p : Fin n → (Fin 4 → ℤ), ∏ a, wilsonMixedPhoton D (p a) (i a) (j a) (l p a) (r p a)) ≤
      (8*wilsonPhotonBudget D)^n := by
  apply le_trans (ENNReal.tsum_le_tsum fun p => prod_le_prod' fun a _ =>
    wilson_mixed_line_bound hD (p a) (i a) (j a) (hl p a) (hr p a))
  rw [wilson_joint_visit_sum (fun p : Fin 4 → ℤ => 8*∑ j, wilsonPhotonAxisWeight D p j) n,ENNReal.tsum_mul_left]
  exact le_rfl

end UV
