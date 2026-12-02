import UV.MatrixAdjugate
import UV.MatrixPencilAnalytic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Jacobi's identity for the actual finite determinant, including singular
matrices.  Its nonsingular specialization identifies the logarithmic
derivative used in the contour construction with the printed matrix trace. -/

noncomputable section
open scoped Matrix.Norms.Elementwise
open Set

namespace UV

variable {n : Type*} [Fintype n] [DecidableEq n]

private def determinantMultilinear :
    ContinuousMultilinearMap ℂ (fun _ : n => n → ℂ) ℂ :=
  { Matrix.detRowAlternating.toMultilinearMap with
    cont := continuous_id.matrix_det }

theorem determinant_updateRow_adjugate (A : Matrix n n ℂ) (i : n) (v : n → ℂ) :
    (A.updateRow i v).det = ∑ j, v j * A.adjugate j i := by
  have hv : v = ∑ j : n, v j • (Pi.single j (1 : ℂ) : n → ℂ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  change Matrix.detRowAlternating.toMultilinearMap
    (Function.update A i (∑ j : n, v j • (Pi.single j (1 : ℂ) : n → ℂ))) = _
  rw [MultilinearMap.map_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (A.updateRow i (v j • (Pi.single j (1 : ℂ) : n → ℂ))).det = _
  rw [Matrix.det_updateRow_smul, ← Matrix.adjugate_apply]

theorem determinant_hasDerivAt {K : ℂ → Matrix n n ℂ} {K' : Matrix n n ℂ} {p : ℂ}
    (hK : HasDerivAt K K' p) :
    HasDerivAt (fun z => (K z).det) ((K p).adjugate * K').trace p := by
  have h := (determinantMultilinear (n := n)).hasFDerivAt (K p)
    |>.comp_hasDerivAt p hK
  convert h using 1
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change ((K p).adjugate * K').trace =
    ∑ i, ((K p).updateRow i (K' i)).det
  simp_rw [determinant_updateRow_adjugate]
  rw [Matrix.trace_mul_comm]
  rfl

theorem determinant_deriv {K : ℂ → Matrix n n ℂ} {p : ℂ}
    (hK : DifferentiableAt ℂ K p) :
    deriv (fun z => (K z).det) p = ((K p).adjugate * deriv K p).trace :=
  (determinant_hasDerivAt hK.hasDerivAt).deriv

theorem matrix_jacobi_logDeriv {K : ℂ → Matrix n n ℂ} {p : ℂ}
    (hK : DifferentiableAt ℂ K p) :
    deriv (fun z => (K z).det) p / (K p).det =
      ((K p)⁻¹ * deriv K p).trace := by
  rw [determinant_deriv hK, Matrix.inv_def]
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rw [Ring.inverse_eq_inv]
  ring

theorem simple_determinant_adjugate_ne_zero {K : ℂ → Matrix n n ℂ} {p : ℂ}
    (hK : DifferentiableAt ℂ K p)
    (hd : deriv (fun z => (K z).det) p ≠ 0) : (K p).adjugate ≠ 0 := by
  intro ha
  apply hd
  rw [determinant_deriv hK, ha, zero_mul]
  simp [Matrix.trace]

theorem matrix_pencil_parameter_hasDerivAt (A D : Matrix n n ℂ) (l : ℂ) :
    HasDerivAt (fun t : ℂ => (A + t • D).det)
      ((A + l • D).adjugate * D).trace l := by
  apply determinant_hasDerivAt
  simpa using ((hasDerivAt_id l).smul_const D).const_add A

theorem matrix_pencil_parameter_deriv (A D : Matrix n n ℂ) :
    deriv (fun l : ℂ => (A + l • D).det) 0 = (A.adjugate * D).trace := by
  simpa using (matrix_pencil_parameter_hasDerivAt A D 0).deriv

end UV
