import UV.PairDiracSpectrum

/-! Exact finite-background relation between the kinetic determinant,
the open inverse and the integrated closed sector. The constant
term depends on the dimension and drops out on subtraction. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {B : Mat J} (h : IsHermitian B) {L a : ℝ} (d : ℕ) (V : ι → Mat J)

theorem det_diag (f : J → ℂ) :
    (diagMap h f).det=∏ i,f i := by
  have he := congrArg Matrix.det (Units.mul_inv (rotation h))
  rw [Matrix.det_mul,Matrix.det_one] at he
  rw [diagMap,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_right_comm,
    he,one_mul]

theorem trace_diag (f : J → ℂ) :
    Matrix.trace (diagMap h f)=∑ i,f i := by
  rw [diagMap,Matrix.trace_mul_comm,←Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,
    Matrix.trace_diagonal]

def kineticMatrix (L a : ℝ) := diagMap h (fun i => kinetic d L a (h.eigenvalues i))
def closedAction (L m : ℝ) (B : Mat J) := ∫ t,evolved d V ∅ L m B t ∂dt

theorem determinant_source (hL : 0<L) (ha : 0<a) :
    kineticMatrix h d L a * coefficient (.charged _ (open_frame d hL ha)) B V ∅=1 ∧
    Real.log ‖(kineticMatrix h d L a).det‖=
      Fintype.card J * (-Real.log L)-(Matrix.trace (closedAction d V L (2*a) (a • B))).re := by
  refine ⟨inverse_operator h V d hL ha,?_⟩
  have hn (i : J) : ‖kinetic d L a (h.eigenvalues i)‖≠0 :=
    norm_ne_zero_iff.mpr (left_ne_zero_of_mul ((inverse_exact d hL ha (h.eigenvalues i)).trans_ne
      one_ne_zero))
  rw [kineticMatrix,det_diag,norm_prod,Real.log_prod _ _ (fun i _ => hn i),closedAction,
    heat_integral h d V hL ha,trace_diag,Complex.re_sum]
  simp only [bare_log d hL ha,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Complex.ofReal_re]

end UV.PairPlane.Diagonal
