import UV.TorBubbleAllModes
import UV.TorBubbleChains

/-! Off-diagonal spin traces. These are needed when the transverse
index is summed inside a chain before taking an absolute value. -/
noncomputable section
open Matrix Real
namespace UV.SoftMass.Torus

def cross (m : ℝ) (i j : Fin 4) (k l : DiracMomentum) :=
  -4*(k i*l j+k j*l i)/((‖k‖^2+m^2)*(‖l‖^2+m^2))

def spin (m : ℝ) (i j : Fin 4) (k l : DiracMomentum) :=
  if i = j then pair m i k l else cross m i j k l

set_option maxHeartbeats 5500000 in
theorem off_numerator (m : ℝ) {i j : Fin 4} (h : i ≠ j) (k l : DiracMomentum) :
    Matrix.trace
      (((Complex.I • euclideanGamma j) * freeDiracNumerator m k) *
        ((Complex.I • euclideanGamma i) * freeDiracNumerator m l)) =
      ((4*(k i*l j+k j*l i) : ℝ) : ℂ) := by
  rw [bareWardNumerator_eq_explicit,bareWardNumerator_eq_explicit]
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | apply Complex.ext <;>
    simp [bareWardNumeratorExplicit, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im] <;> ring

theorem spin_eq (m : ℝ) (i j : Fin 4) (k l : DiracMomentum) :
    (spin m i j k l:ℂ) =
    Matrix.trace (freeDiracPropagator m k * euclideanGamma i *
      freeDiracPropagator m l * euclideanGamma j) := by
  by_cases h : i=j
  · subst j
    exact (show spin m i i k l = pair m i k l from if_pos rfl) ▸ pair_eq m i k l
  have e : Matrix.trace (bareWardLine m k j * bareWardLine m l i) =
      -Matrix.trace (freeDiracPropagator m k * euclideanGamma i *
      freeDiracPropagator m l * euclideanGamma j) := by
    unfold bareWardLine
    rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul,
      smul_eq_mul,smul_eq_mul,←mul_assoc,Complex.I_mul_I,neg_one_mul]
    congr 1
    rw [Matrix.trace_mul_cycle (freeDiracPropagator m k * euclideanGamma i)
      (freeDiracPropagator m l) (euclideanGamma j)]
    simp only [mul_assoc]
  have line (q : DiracMomentum) (a : Fin 4) : bareWardLine m q a =
      ((‖q‖^2+m^2:ℝ):ℂ)⁻¹ • ((Complex.I • euclideanGamma a) * freeDiracNumerator m q) := by
    simp only [bareWardLine,freeDiracPropagator,Matrix.mul_smul]
  rw [←neg_inj,←e,line,line,smul_mul_smul,Matrix.trace_smul,off_numerator m h,
    spin,if_neg h,cross,smul_eq_mul]
  push_cast
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem full_spin (L m e : ℝ) (i j : Fin 4) (k l : DiracMomentum) :
    ((freeDiracPropagator m k*mark L e i k l)*(freeDiracPropagator m l*mark L e j l k)).trace /
      ((2*π)^4:ℝ) =
    ((-e^2/(2*π)^4 * exp (-2*L*(‖k‖+‖l‖)) * spin m i j k l:ℝ):ℂ) := by
  have ex : exp (-2*L*(‖k‖+‖l‖)) = (exp (-L*‖k‖))^2*(exp (-L*‖l‖))^2 := by
    rw [sq,sq,←exp_add,←exp_add,←exp_add]
    congr 1
    ring
  rw [mark,mark,mul_smul_comm,mul_smul_comm,smul_mul_smul,trace_smul,smul_eq_mul,ex,
    Complex.ofReal_mul,spin_eq]
  push_cast
  simp only [mul_assoc]
  ring_nf
  simp only [Complex.I_sq]
  ring

end UV.SoftMass.Torus
