import UV.ExpandedRadialOperatorHeatModes

/-!
Convergence and a pointwise bound for the diagonal spectral heat series
of the actual radial Green eigenbasis. The positive reciprocal
eigenvalues and their inverse-square summability are proved from the
literal Green operator; they are not extra spectral assumptions.
-/

noncomputable section

open Real Set Filter MeasureTheory
open UV.CollarEigenmode
open scoped InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem fourth_power_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    x^4 * Real.exp (-x) ≤ 24 := by
  have h := Real.pow_div_factorial_le_exp x hx 4
  norm_num [Nat.factorial] at h
  have hp := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hp
  nlinarith only [hp]

theorem heat_polynomial_bound {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    x^2 * Real.exp (-(t*x)) ≤ (24/t^4) * (x⁻¹)^2 := by
  calc
    _ = ((t*x)^4 * Real.exp (-(t*x))) * ((t^4)⁻¹ * (x⁻¹)^2) := by
      field_simp [ht.ne', hx.ne']
    _ ≤ 24 * ((t^4)⁻¹ * (x⁻¹)^2) :=
      mul_le_mul_of_nonneg_right (fourth_power_exp_neg_le (mul_pos ht hx).le)
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg ht.le 4)) (sq_nonneg _))
    _ = _ := by ring

theorem actual_green_eigenvalues_square_summable {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) : Summable (fun i => (e i)^2) := by
  have h := greenOperator_square_columns b hc
  simpa only [he, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
    sq_abs] using h

def spectralHeatDiagonal {ι : Type*} (c : ℝ)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ) (t r : ℝ) : ℝ :=
  ∑' i, Real.exp (-(t * (e i)⁻¹)) * (greenEigenmode c (e i) (b i) r)^2

theorem actual_heat_diagonal_summable {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i)
    {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Summable (fun i => Real.exp (-(t * (e i)⁻¹)) * (greenEigenmode c (e i) (b i) r)^2) := by
  obtain ⟨B, hB, hbound⟩ := greenEigenmode_uniform_bound hc
  have hsum := (actual_green_eigenvalues_square_summable hc b e he).mul_left (B^2 * (24/t^4))
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) _ hsum
  intro i
  have hp := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  have hm := pow_le_pow_left₀ (abs_nonneg _) (hbound (e i) (b i) hp
    (b.orthonormal.norm_eq_one i) r) 2
  rw [sq_abs, mul_pow] at hm
  have hP := heat_polynomial_bound ht (inv_pos.mpr hp)
  rw [inv_inv] at hP
  calc
    _ ≤ Real.exp (-(t * (e i)⁻¹)) * (B^2 * ((e i)⁻¹)^2) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)
    _ = B^2 * (((e i)⁻¹)^2 * Real.exp (-(t * (e i)⁻¹))) := by ring
    _ ≤ B^2 * ((24/t^4) * (e i)^2) := mul_le_mul_of_nonneg_left hP (sq_nonneg _)
    _ = _ := by ring

private theorem square_of_exp_bound {z A x : ℝ}
    (h : |z| ≤ A * Real.exp x) : z^2 ≤ A^2 * Real.exp (2*x) := by
  have hs := pow_le_pow_left₀ (abs_nonneg z) h 2
  rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hs
  exact hs

private theorem heat_term_split {t E B R z P : ℝ}
    (ht : 0 < t) (hE : 0 < E) (hP : 0 ≤ P)
    (hz : z^2 ≤ B^2 * E^2)
    (hlow : E ≤ R → z^2 ≤ B^2 * E^2 * P) :
    Real.exp (-((2*t)*E)) * z^2 ≤
      (B^2 * (24/t^4) * (E⁻¹)^2) * (P + Real.exp (-(t*R))) := by
  have hpoly := heat_polynomial_bound ht hE
  have hprod : Real.exp (-((2*t)*E)) =
      Real.exp (-(t*E)) * Real.exp (-(t*E)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbase : 0 ≤ B^2 * (24/t^4) * (E⁻¹)^2 := by positivity
  by_cases hER : E ≤ R
  · calc
      _ ≤ Real.exp (-((2*t)*E)) * (B^2 * E^2 * P) :=
        mul_le_mul_of_nonneg_left (hlow hER) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(t*E)) * (B^2 * E^2 * P) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
          (mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg E)) hP)
      _ = B^2 * (E^2 * Real.exp (-(t*E))) * P := by ring
      _ ≤ B^2 * ((24/t^4) * (E⁻¹)^2) * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (sq_nonneg B)) hP
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _)) hbase
  · have htail : Real.exp (-(t*E)) ≤ Real.exp (-(t*R)) :=
      Real.exp_le_exp.mpr (by nlinarith [lt_of_not_ge hER])
    calc
      _ ≤ Real.exp (-((2*t)*E)) * (B^2 * E^2) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)
      _ = B^2 * (E^2 * Real.exp (-(t*E))) * Real.exp (-(t*E)) := by
        rw [hprod]
        ring
      _ ≤ B^2 * ((24/t^4) * (E⁻¹)^2) * Real.exp (-(t*R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpoly (sq_nonneg B)) htail
          (Real.exp_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hP) hbase

/-- A direct two-scale diagonal bound for every actual Green eigenbasis.
Both the eigenvalues and the eigenfunctions refer to the literal radial
operator. No heat-kernel comparison or Brownian representation is a
hypothesis of this theorem. -/
theorem actual_heat_diagonal_two_scale_bound {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℝ), 0 < t → 0 < r → 2*r ≤ 1 →
      spectralHeatDiagonal c b e (2*t) r ≤ (C/t^4) *
        (Real.exp (-(7*c/8)/r^3) + Real.exp (-(t * ((27*c^2/1024)/r^8)))) := by
  obtain ⟨B, hB, hbound⟩ := greenEigenmode_uniform_bound hc
  have hsum := actual_green_eigenvalues_square_summable hc b e he
  let H := ∑' i, (e i)^2
  have hH : 0 ≤ H := tsum_nonneg (fun i => sq_nonneg _)
  refine ⟨B^2 * 24 * H, by positivity, ?_⟩
  intro t r ht hr hr1
  let P := Real.exp (-(7*c/8)/r^3)
  let R := (27*c^2/1024)/r^8
  have hR : R = ((3*c)^2 - (3*(c/2))^2)/(2*r)^8 := by
    dsimp [R]
    field_simp [hr.ne']
    ring
  have hterm (i : ι) : Real.exp (-((2*t)*(e i)⁻¹)) * (greenEigenmode c (e i) (b i) r)^2 ≤
      (B^2 * (24/t^4) * (P + Real.exp (-(t*R)))) * (e i)^2 := by
    have hp := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
    have hEi : 0 < (e i)⁻¹ := inv_pos.mpr hp
    have hz := pow_le_pow_left₀ (abs_nonneg _) (hbound (e i) (b i) hp
      (b.orthonormal.norm_eq_one i) r) 2
    rw [sq_abs, mul_pow] at hz
    have hlow (hl : (e i)⁻¹ ≤ R) :
        (greenEigenmode c (e i) (b i) r)^2 ≤ B^2 * ((e i)⁻¹)^2 * P := by
      have henergy : (e i)⁻¹ * (2*r)^8 ≤ (3*c)^2 - (3*(c/2))^2 :=
        (le_div_iff₀ (pow_pos (show 0 < 2*r by positivity) 8)).mp (hR ▸ hl)
      have hb := greenEigenmode_low_energy_bound hc hp hr hr1 (b i) (he i)
        (hbound (e i) (b i) hp (b.orthonormal.norm_eq_one i) (2*r)) henergy
      have hBE : 0 ≤ B * (e i)⁻¹ := mul_nonneg hB hEi.le
      have hb' : |greenEigenmode c (e i) (b i) r| ≤
          (B * (e i)⁻¹) * Real.exp (-(7*c/16)/r^3) :=
        hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
      have hs := square_of_exp_bound hb'
      convert hs using 1
      rw [mul_pow]
      dsimp [P]
      congr 2
      ring
    have h := heat_term_split ht hEi (Real.exp_nonneg _) hz hlow
    rw [inv_inv] at h
    convert h using 1
    ring
  have hmajor := hsum.mul_left (B^2 * (24/t^4) * (P + Real.exp (-(t*R))))
  have h := Summable.tsum_le_tsum hterm
    (actual_heat_diagonal_summable hc b e he (mul_pos (by norm_num) ht) r) hmajor
  rw [tsum_mul_left] at h
  convert h using 1
  dsimp [spectralHeatDiagonal, P, R, H]
  ring

/-- The diagonal construction and its bound exist for the actual radial
operator at every positive angular coefficient. -/
theorem exists_actual_heat_diagonal_two_scale_bound {c : ℝ} (hc : 0 < c) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ),
      (∀ i, greenOperator hc (b i) = e i • b i) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℝ), 0 < t → 0 < r → 2*r ≤ 1 →
        spectralHeatDiagonal c b e (2*t) r ≤ (C/t^4) *
          (Real.exp (-(7*c/8)/r^3) + Real.exp (-(t * ((27*c^2/1024)/r^8)))) := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hc
  exact ⟨ι, b, e, he, actual_heat_diagonal_two_scale_bound hc b e he⟩

end UV.ExpandedRadialOperator
