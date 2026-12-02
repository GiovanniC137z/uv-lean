import UV.MatrixPole
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! Concrete examples separating a determinant pole from its readout,
a residue from a projector, and finite samples from a contour certificate. -/

noncomputable section
open Complex Filter Set Metric Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace UV

def darkReadoutPencil (p z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z - p, 0; 0, 1]

def darkReadoutOutput : Matrix (Fin 1) (Fin 2) ℂ := fun _ => ![0, 1]

def darkReadoutInput : Matrix (Fin 2) (Fin 1) ℂ := fun i _ => ![0, 1] i

def darkReadout (p z : ℂ) : ℂ :=
  matrixInverseObservable (darkReadoutPencil p)
    (fun _ => darkReadoutOutput) (fun _ => darkReadoutInput) z 0 0

theorem darkReadoutPencil_determinant (p z : ℂ) :
    (darkReadoutPencil p z).det = z - p := by
  simp [darkReadoutPencil, Matrix.det_fin_two]

theorem darkReadoutPencil_simple_zero (p : ℂ) :
    (darkReadoutPencil p p).det = 0 ∧
      HasDerivAt (fun z => (darkReadoutPencil p z).det) 1 p := by
  simp only [darkReadoutPencil_determinant, sub_self, true_and]
  exact (hasDerivAt_id p).sub_const p

theorem darkReadout_eq_one (p : ℂ) {z : ℂ} (hz : z ≠ p) : darkReadout p z = 1 := by
  simp [darkReadout, matrixInverseObservable, darkReadoutPencil,
    darkReadoutOutput, darkReadoutInput, Matrix.inv_def, Matrix.det_fin_two,
    Matrix.adjugate_fin_two, Ring.inverse_eq_inv, Matrix.mul_apply,
    Fin.sum_univ_two, sub_ne_zero.mpr hz]

/-- The observable agrees with the entire constant one off the pole. Its
library value at the singular inverse is immaterial to the punctured residue. -/
theorem darkReadout_residue_zero (p : ℂ) : simplePoleResidue (darkReadout p) p = 0 := by
  have h := simplePole_residue (f := darkReadout p) (G := fun z : ℂ => z - p)
    (mem_ball_self (show (0 : ℝ) < 1 by norm_num))
    ((differentiable_id.sub_const p).differentiableOn) (fun z _ hz => by
      rw [darkReadout_eq_one p hz, smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hz)])
  simpa using h

theorem scalar_double_pencil_residue (p : ℂ) :
    simplePoleResidue (fun z : ℂ => (2 * (z - p))⁻¹) p = (1 / 2 : ℂ) := by
  apply simplePole_residue (G := fun _ : ℂ => (1 / 2 : ℂ))
    (mem_ball_self (show (0 : ℝ) < 1 by norm_num)) (differentiableOn_const _)
  intro z _ _
  simp only [smul_eq_mul, _root_.mul_inv_rev, one_div]

theorem scalar_double_pencil_residue_not_idempotent (p : ℂ) :
    let r := simplePoleResidue (fun z : ℂ => (2 * (z - p))⁻¹) p
    r * r ≠ r := by
  dsimp only
  rw [scalar_double_pencil_residue]
  norm_num

def finiteSamplePolynomial (n : ℕ) (r : ℝ) (z : ℂ) : ℂ := 1 + (z / (r : ℂ)) ^ n

def finiteSampleNode (n j : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((2 * Real.pi * Complex.I : ℂ) * j / n)

def finiteSampleHiddenZero (n : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((Real.pi * Complex.I : ℂ) / n)

theorem finiteSamplePolynomial_at_nodes {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : r ≠ 0) (j : ℕ) :
    finiteSamplePolynomial n r (finiteSampleNode n j r) = 2 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  unfold finiteSamplePolynomial finiteSampleNode
  rw [mul_div_cancel_left₀ _ hrc, ← Complex.exp_nat_mul]
  have he : (n : ℂ) * ((2 * Real.pi * Complex.I : ℂ) * j / n) =
      (j : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
  rw [he, Complex.exp_nat_mul_two_pi_mul_I]
  norm_num

theorem finiteSamplePolynomial_hidden_zero {n : ℕ} (hn : 0 < n) {r : ℝ}
    (hr : r ≠ 0) : finiteSamplePolynomial n r (finiteSampleHiddenZero n r) = 0 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  unfold finiteSamplePolynomial finiteSampleHiddenZero
  rw [mul_div_cancel_left₀ _ hrc, ← Complex.exp_nat_mul]
  have he : (n : ℂ) * ((Real.pi * Complex.I : ℂ) / n) = Real.pi * Complex.I := by
    field_simp
  rw [he, Complex.exp_pi_mul_I]
  ring

theorem finiteSampleHiddenZero_on_circle (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    finiteSampleHiddenZero n r ∈ sphere (0 : ℂ) r := by
  simp [finiteSampleHiddenZero, Complex.norm_exp,
    abs_of_nonneg hr, Complex.div_re]

/-- Arbitrarily many prescribed positive samples coexist with an actual
zero on the same contour. -/
theorem finite_samples_do_not_certify_contour {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr : 0 < r) :
    (∀ j : Fin n, finiteSamplePolynomial n r (finiteSampleNode n j r) = 2) ∧
      ∃ z ∈ sphere (0 : ℂ) r, finiteSamplePolynomial n r z = 0 := by
  exact ⟨fun j => finiteSamplePolynomial_at_nodes hn hr.ne' j,
    finiteSampleHiddenZero n r, finiteSampleHiddenZero_on_circle n hr.le,
    finiteSamplePolynomial_hidden_zero hn hr.ne'⟩

end UV
