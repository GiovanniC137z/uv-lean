import UV.CliffordWard
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! The real trace of the paired Euclidean Dirac comparison.  Its
quaternionic structure fixes every massive inverse and each imaginary
Clifford generator. It is multiplicative in the original order. -/

noncomputable section
open scoped ComplexConjugate Matrix.Norms.L2Operator
namespace UV.MarkedRay

set_option maxHeartbeats 1800000

def Jspin : DiracMatrix := !![0,0,0,-1; 0,0,-1,0; 0,1,0,0; 1,0,0,0]

def barSpin (X : DiracMatrix) : DiracMatrix := Matrix.of fun i j => conj (X i j)

theorem Jspin_inv : Jspin * Jspin = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Jspin, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem bar_Jspin : barSpin Jspin = Jspin := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [barSpin,Jspin]

theorem bar_involutive (X : DiracMatrix) : barSpin (barSpin X) = X := by
  ext i j
  simp [barSpin]

theorem bar_mul (X Y : DiracMatrix) : barSpin (X * Y) = barSpin X * barSpin Y := by
  ext i j
  simp [barSpin, Matrix.mul_apply]

theorem bar_smul (c : ℂ) (X : DiracMatrix) : barSpin (c • X) = conj c • barSpin X := by
  ext i j
  simp [barSpin]

theorem bar_neg (X : DiracMatrix) : barSpin (-X) = -barSpin X := by
  ext i j
  simp [barSpin]

def reflectSpin (X : DiracMatrix) := -Jspin * barSpin X * Jspin

theorem spin_twice (X : DiracMatrix) : reflectSpin (reflectSpin X) = X := by
  simp only [reflectSpin, bar_mul, bar_neg, bar_Jspin, bar_involutive, neg_mul, mul_neg, neg_neg]
  simp only [mul_assoc, Jspin_inv, mul_neg, mul_one]
  rw [← mul_assoc, Jspin_inv]
  simp

theorem spin_add (X Y : DiracMatrix) : reflectSpin (X+Y) = reflectSpin X + reflectSpin Y := by
  have h : barSpin (X+Y) = barSpin X + barSpin Y := by ext i j; simp [barSpin]
  rw [reflectSpin, h, mul_add, add_mul]
  rfl

theorem spin_smul (c : ℂ) (X : DiracMatrix) :
    reflectSpin (c • X) = conj c • reflectSpin X := by
  simp only [reflectSpin, bar_smul, mul_smul_comm, smul_mul_assoc]

def reality : DiracMatrix ≃L[ℝ] DiracMatrix :=
  LinearEquiv.toContinuousLinearEquiv (show DiracMatrix ≃ₗ[ℝ] DiracMatrix from
    { toFun := reflectSpin
      invFun := reflectSpin
      map_add' := spin_add
      map_smul' := by
        intro c X
        change reflectSpin (c • X) = c • reflectSpin X
        simp only [← Complex.coe_smul, spin_smul, Complex.conj_ofReal]
      left_inv := spin_twice
      right_inv := spin_twice })

theorem spin_mul (X Y : DiracMatrix) :
    reflectSpin (X*Y) = reflectSpin X * reflectSpin Y := by
  simp only [reflectSpin,bar_mul,mul_assoc]
  rw [← mul_assoc Jspin (-Jspin), mul_neg, Jspin_inv, neg_neg, one_mul]

theorem spin_one : reflectSpin 1 = 1 := by
  have h : barSpin 1 = 1 := by ext i j; simp [barSpin,Matrix.one_apply]
  rw [reflectSpin, h, mul_one, neg_mul, Jspin_inv, neg_neg]

theorem spin_gamma (i : Fin 4) : reflectSpin (euclideanGamma i) = -euclideanGamma i := by
  have hc : barSpin (euclideanGamma i) =
      if i.val = 0 ∨ i.val = 2 then euclideanGamma i else -euclideanGamma i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      norm_num [barSpin,euclideanGamma]
  rw [reflectSpin,hc]
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [Jspin,euclideanGamma,Matrix.mul_apply,Fin.sum_univ_succ]

theorem spin_slash (k : DiracMomentum) : reflectSpin (diracSlash k) = -diracSlash k := by
  simp only [diracSlash, Fin.sum_univ_four, spin_smul, spin_add, spin_gamma,
    Complex.conj_ofReal, smul_neg, neg_add]

theorem spin_massive (m : ℝ) (k : DiracMomentum) :
    reflectSpin (freeDiracPropagator m k) = freeDiracPropagator m k := by
  have hneg (X : DiracMatrix) : reflectSpin (-X) = -reflectSpin X := by
    simp only [reflectSpin, bar_neg, mul_neg, neg_mul]
  simp only [freeDiracPropagator, freeDiracNumerator, spin_add, hneg, spin_smul, spin_slash,
    spin_one, map_inv₀, Complex.conj_ofReal, Complex.conj_I, neg_neg, smul_neg, neg_smul]

theorem spin_real_trace {X : DiracMatrix} (h : reflectSpin X = X) :
    (X.trace.re : ℂ) = X.trace := by
  have hc : conj X.trace = X.trace := by
    have he : conj X.trace = (barSpin X).trace := by
      simp [barSpin, Matrix.trace, Matrix.diag]
    rw [he]
    conv_rhs => rw [← h, reflectSpin, Matrix.trace_mul_comm _ Jspin, ← mul_assoc,
      mul_neg, Jspin_inv, neg_neg, one_mul]
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  exact Complex.ext (by simp) (by simp; linarith)

end UV.MarkedRay
