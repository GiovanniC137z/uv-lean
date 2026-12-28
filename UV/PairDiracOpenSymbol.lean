import UV.PairDiracRight
import UV.PairDiracStrip

/-! Dimensionless spectral variable z, with physical mass m = 2a.
The open symbol is exactly L(m−i a z)F(m²+(a z)²). The same
positive mass that opens the gap controls both strip boundaries. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {a L : ℝ} {z : ℂ}

def squareMass (a : ℝ) (z : ℂ) := (a:ℂ)^2*(4+z^2)
def openNumerator (a : ℝ) (z : ℂ) := (a:ℂ)*(2-Complex.I*z)
def openSymbol (d : ℕ) (L a : ℝ) (z : ℂ) :=
  (L:ℂ)*openNumerator a z*F d L (squareMass a z)

theorem square_re (a : ℝ) (z : ℂ) :
    (squareMass a z).re=a^2*(4+z.re^2-z.im^2) := by
  simp [squareMass,pow_two]
  ring_nf
  simp

theorem square_pos (a : ℝ) (hz : z∈band) : a^2≤(squareMass a z).re := by
  have hh : |z.im|≤1 := hz
  rw [square_re]
  exact le_mul_of_one_le_right (sq_nonneg _) (by
    nlinarith [sq_nonneg z.re,abs_le.mp hh |>.1,abs_le.mp hh |>.2])

theorem numerator_at (a : ℝ) (z : ℂ) :
    ‖openNumerator a z‖^2=a^2*((2+z.im)^2+z.re^2) := by
  rw [openNumerator,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im]
  norm_num
  ring_nf
  simp

theorem numerator_le (a : ℝ) (hz : z∈band) :
    ‖openNumerator a z‖^2≤ 2^2*‖squareMass a z‖ := by
  have hh : |z.im|≤1 := hz
  apply le_trans _ (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _))
  rw [numerator_at,square_re,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    nlinarith [sq_nonneg z.re,abs_le.mp hh |>.1,abs_le.mp hh |>.2]) (sq_nonneg _)

theorem root_norm {w : ℂ} (hw : w≠0) : ‖Complex.exp (Complex.log w/2)‖^2=‖w‖ := by
  rw [← norm_pow,sq,← Complex.exp_add,add_halves,Complex.exp_log hw]

theorem open_frame (d : ℕ) (hL : 0<L) (ha : 0<a) : Frame (openSymbol d L a) := by
  have hp {z} (hz : z∈band) := (sq_pos_of_pos ha).trans_le (square_pos a hz)
  refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_,L*2*Real.exp (mass d L/a^2),?_⟩
  · have hc : DifferentiableAt ℂ (squareMass a) z := by unfold squareMass;fun_prop
    have hf : DifferentiableAt ℂ (F d L) (squareMass a z) := by
      have hl := Complex.differentiableAt_log (Or.inl (hp hz))
      exact (right_diff d hL (hp hz)).cexp.div ((hl.div_const 2).cexp) (Complex.exp_ne_zero _)
    exact DifferentiableAt.mul (by unfold openNumerator;fun_prop) (hf.comp z hc)
  intro z hz
  have hn := norm_pos_iff.mp ((hp hz).trans_le (Complex.re_le_norm _))
  have hs : ‖openNumerator a z‖≤2*‖Complex.exp (Complex.log (squareMass a z)/2)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,root_norm hn]
    exact numerator_le a hz
  have he := (Complex.re_le_norm _).trans (right_cost d hL (sq_pos_of_pos ha) (square_pos a hz)).2
  rw [openSymbol,F,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hL.le,norm_div,
    norm_exp]
  have hx : 0<‖Complex.exp (Complex.log (squareMass a z)/2)‖ :=
    norm_pos_iff.mpr (Complex.exp_ne_zero _)
  rw [←mul_div_assoc,div_le_iff₀ hx]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hL.le)
    (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity))
  exact le_of_eq (by ring)

end UV.PairPlane.Diagonal
