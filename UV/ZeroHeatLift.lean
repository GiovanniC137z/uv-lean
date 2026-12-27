import UV.ChordFinishDerivative
import UV.WilsonChargePhase

/-! Each electric mark uses the original oriented Wilson phase.
The comparison at twice the width is a summable majorant only.
It does not change the operator, even at large positive width. -/

noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge
open UV.RelativeSoft.Chord
open scoped RealInnerProductSpace
namespace UV.BoundedHop

set_option maxHeartbeats 1000000

local notation "V" => OSFourSpace

def liftCost (σ : ℝ) (n : ℕ) := 64 * (n.factorial:ℝ) * exp (2*σ^2)

theorem lift_cost_pos (σ : ℝ) (n : ℕ) : 0 ≤ liftCost σ n := by
  unfold liftCost
  positivity

theorem lift_moment {σ : ℝ} (hs : 0 < σ) (n : ℕ) (v : V) :
    ‖v‖ ^ n * liftSize σ v ≤ liftCost σ n * liftSize (2*σ) v := by
  let x := ‖v‖
  have hx : 0 ≤ x := norm_nonneg _
  have hc : x^n ≤ (n.factorial:ℝ) * exp x := by
    simpa only [mul_comm] using (div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos :
      (0:ℝ)<n.factorial)).mp (Real.pow_div_factorial_le_exp x hx n)
  have h : x + -x^2/(4*σ^2) ≤ 2*σ^2 + -x^2/(4*(2*σ)^2) := by
    field_simp
    nlinarith [sq_nonneg (x-4*σ^2),sq_nonneg x,sq_nonneg (σ^2)]
  have he : x^n * exp (-x^2/(4*σ^2)) ≤
      (n.factorial:ℝ) * (exp (2*σ^2) * exp (-x^2/(4*(2*σ)^2))) := by
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [mul_assoc,←exp_add,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)
  have hh := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ x / ((4*π*σ^2)^2*σ^2))
  simp only [liftSize,density_eq,liftCost]
  dsimp only [x] at hh
  convert hh using 1 <;> ring

open private generator from UV.WilsonChargePhase

variable {σ : ℝ} (hs : 0 < σ) {A : V → V} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖A x‖ ≤ M)

include hb in
theorem line_size (x z : V) : |line A x z| ≤ M * ‖z‖ := by
  have g := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun t => ⟪z,A (x+t • z)⟫) (C:=‖z‖*M) (fun t _ => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)))
  simpa only [line,Real.norm_eq_abs,sub_zero,abs_one,mul_one,one_mul,mul_comm] using g

theorem phase_marks (n : ℕ) (σ e : ℝ) (A : V → V) (x z : V) (i j : Fin 4) :
    marked n σ e A x z i j = phaseMark n e (-line A x z) * spinKernel σ z i j := by
  let y := line A x z
  have hg : phaseMark n e (-y) =
      ((y:ℂ)*Complex.I)^n * Complex.exp (((e*y:ℝ):ℂ)*Complex.I) := by
    unfold phaseMark
    rw [show generator (-y) = (y:ℂ)*Complex.I by simp [generator,mul_comm],
      Complex.ofReal_mul,mul_assoc]
  rw [hg]
  exact (mul_assoc _ _ _).symm

include hs hb hM

theorem mark_estimate (n : ℕ) (e : ℝ) (x z : V) (i j : Fin 4) :
    ‖marked n σ e A x z i j‖ ≤ M^n * liftCost σ n * liftSize (2*σ) z := by
  rw [phase_marks,norm_mul,phase_mark_norm,abs_neg]
  have hspin : ‖spinKernel σ z i j‖ ≤ liftSize σ z := by
    rw [← spinHS_norm hs]
    exact PiLp.norm_apply_le (spinHS σ z) (i,j)
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (line_size hb x z) n)
    hspin (norm_nonneg _) (by positivity)).trans
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (lift_moment hs n z) (by positivity)

theorem mark_error (n : ℕ) (e h : ℝ) (x z : V) (i j : Fin 4) :
    ‖marked n σ (e+h) A x z i j - marked n σ e A x z i j -
      h • marked (n+1) σ e A x z i j‖ ≤
      (3*‖h‖^2) * (M^(n+2) * liftCost σ (n+2) * liftSize (2*σ) z) := by
  simp only [phase_marks, ← smul_mul_assoc, ← sub_mul,norm_mul]
  have he := mul_le_mul_of_nonneg_right (marked_charge_remainder n e h (-line A x z))
    (norm_nonneg (spinKernel σ z i j))
  apply he.trans
  rw [mul_assoc, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [phase_marks,norm_mul,phase_mark_norm] using mark_estimate hs hM hb (n+2) e x z i j

end UV.BoundedHop