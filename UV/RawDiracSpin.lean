import UV.CliffordWard

noncomputable section
namespace UV.RawDirac
open scoped Matrix

def shift (b : ℝ) : Fin 4 → ℝ := ![b,b,-b,-b]

theorem curvature_spin (b : ℝ) :
    (-(Complex.I * (b : ℂ))) • (euclideanGamma 0 * euclideanGamma 1) =
      Matrix.diagonal (fun k => (shift b k : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [shift, euclideanGamma, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq]

end UV.RawDirac
