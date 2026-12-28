import UV.PairDiracOpenSymbol
import UV.PairDiracDiagonalize

/-! The open symbol really is the inverse of the specified charged
bilinear. The scalar logarithm determining the even response is
evaluated on the very same spectrum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {a L : ℝ}

def physicalSquare (a p : ℝ) := (2*a)^2+(a*p)^2
def signedDirac (a p : ℝ) := (2*(a:ℂ))+Complex.I*((a:ℂ)*p)

def kinetic (d : ℕ) (L a p : ℝ) :=
  (L:ℂ)⁻¹*(signedDirac a p/Complex.exp (Complex.log (physicalSquare a p:ℂ)/2))*
    Complex.exp (-PhiC d L (physicalSquare a p))

theorem square_real (a p : ℝ) : squareMass a p=(physicalSquare a p:ℂ) := by
  rw [squareMass,physicalSquare]
  push_cast
  ring

theorem pair_value (a p : ℝ) : signedDirac a p*openNumerator a p=(physicalSquare a p:ℂ) := by
  rw [signedDirac,openNumerator,physicalSquare]
  push_cast
  ring_nf
  <;> simp [I_sq]
  <;> ring

theorem positive_mass (ha : 0<a) (p : ℝ) : 0<physicalSquare a p := by
  unfold physicalSquare;positivity

theorem inverse_exact (d : ℕ) (hL : 0<L) (ha : 0<a) (p : ℝ) :
    kinetic d L a p*openSymbol d L a p=1 := by
  have hx : (physicalSquare a p:ℂ)≠0 := by exact_mod_cast (positive_mass ha p).ne'
  have hl : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  rw [kinetic,openSymbol,F,square_real,Complex.exp_neg]
  have hp : Complex.exp (Complex.log (physicalSquare a p:ℂ)/2)^2=(physicalSquare a p:ℂ) := by
    rw [sq,←Complex.exp_add,add_halves,Complex.exp_log hx]
  have h₁ := Complex.exp_ne_zero (Complex.log (physicalSquare a p:ℂ)/2)
  have h₂ := Complex.exp_ne_zero (PhiC d L (physicalSquare a p))
  field_simp
  linear_combination pair_value a p - hp

theorem signed_norm (a p : ℝ) : ‖signedDirac a p‖^2=physicalSquare a p := by
  rw [←normSq_eq_norm_sq,Complex.normSq_apply]
  simp [signedDirac,physicalSquare,pow_two]

theorem bare_log (d : ℕ) (hL : 0<L) (ha : 0<a) (p : ℝ) :
    Real.log ‖kinetic d L a p‖= -Real.log L-Phi d L (physicalSquare a p) := by
  have hx : (physicalSquare a p:ℂ)≠0 := by exact_mod_cast (positive_mass ha p).ne'
  have he : ‖signedDirac a p‖=‖Complex.exp (Complex.log (physicalSquare a p:ℂ)/2)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [root_norm hx,Complex.norm_real,Real.norm_of_nonneg (positive_mass ha p).le,signed_norm]
  rw [kinetic,norm_mul,norm_mul,norm_inv,norm_div,he,div_self
      (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),mul_one,Complex.norm_real,
    Real.norm_of_nonneg hL.le,norm_exp,PhiC_real,neg_re,ofReal_re,
    Real.log_mul (inv_ne_zero hL.ne') (Real.exp_pos _).ne',Real.log_inv,Real.log_exp]
  ring

variable {J ι : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]

theorem inverse_operator {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)
    (d : ℕ) (hL : 0<L) (ha : 0<a) :
    diagMap h (fun i => kinetic d L a (h.eigenvalues i)) *
      coefficient (.charged _ (open_frame d hL ha)) B V ∅=1 := by
  rw [free_operator h,diag_mul]
  simp only [value,inverse_exact d hL ha,diag_one]

end UV.PairPlane.Diagonal
