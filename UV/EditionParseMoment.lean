import UV.EditionParseAxis
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The change of variables for the first moment with m L = 1. -/
noncomputable section
namespace UV.EditionParse
open Real MeasureTheory Set
open scoped ENNReal

def transfer (m y : ℝ) := 2*m^2*(1+√(1+y^2))
def argument (m s : ℝ) := m⁻¹ * √(s*(s/(4*m^2)-1))

variable {m : ℝ} (hm : 0 < m)
include hm

theorem transfer_inv {y : ℝ} (hy : 0 < y) : argument m (transfer m y) = y := by
  have he : transfer m y * (transfer m y / (4*m^2)-1) = (m*y)^2 := by
    unfold transfer
    field_simp
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+y^2)]
  rw [argument,he,sqrt_sq (by positivity),inv_mul_cancel_left₀ hm.ne']

theorem transfer_image : transfer m '' Ioi 0 = Ioi (4*m^2) := by
  ext s
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h : 1 < √(1+y^2) := by
      nlinarith [sq_sqrt (by positivity : 0 ≤ 1+y^2),sqrt_nonneg (1+y^2),sq_pos_of_pos (mem_Ioi.mp hy)]
    rw [mem_Ioi,transfer]
    nlinarith [mul_lt_mul_of_pos_left h (sq_pos_of_pos hm)]
  · intro hs
    have ha : 1 < s/(2*m^2)-1 := by
      rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
      linarith [mem_Ioi.mp hs]
    let a := s/(2*m^2)-1
    have h : 0 < a^2-1 := by unfold a; nlinarith
    refine ⟨√(a^2-1),sqrt_pos.mpr h,?_⟩
    rw [transfer,sq_sqrt h.le,add_sub_cancel, sqrt_sq (by unfold a; linarith)]
    unfold a
    field_simp
    ring

theorem first_moment {ρ : ℝ → ℝ} (hρ : ∀ s, 4*m^2 < s → ρ s ≤ 1/(12*π^2)) :
    (∫⁻ s in Ioi (4*m^2), ENNReal.ofReal (s * ρ s * χ 246 (argument m s)^2)) ≤
    ENNReal.ofReal (m^4/(3*π^2)) * ∫⁻ y in Ioi 0, ENNReal.ofReal ((2+y)*χ 246 y^2) := by
  have hi : InjOn (transfer m) (Ioi 0) := by
    intro x hx y hy he
    rw [←transfer_inv hm (mem_Ioi.mp hx),he,transfer_inv hm (mem_Ioi.mp hy)]
  have hd (y : ℝ) (_ : y ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (transfer m) (2*m^2*(y/√(1+y^2))) (Ioi 0) y := by
    have h := ((((hasDerivAt_id' y).pow 2).const_add 1).sqrt
      (by simp only [Pi.pow_apply]; positivity)).const_add 1
    convert (h.const_mul (2*m^2)).hasDerivWithinAt using 1
    simp
    ring_nf; simp
  rw [←transfer_image hm,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioi
  intro y hy
  have hy' := mem_Ioi.mp hy
  have hp : 0 < transfer m y := by unfold transfer; positivity
  have hρ' := hρ (transfer m y) (mem_Ioi.mp ((transfer_image hm) ▸ mem_image_of_mem (transfer m) hy))
  rw [transfer_inv hm hy',abs_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : y/√(1+y^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+y^2),sqrt_nonneg (1+y^2)]
  have h2 : transfer m y ≤ 2*m^2*(2+y) := by
    unfold transfer
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_sqrt (by positivity : 0 ≤ 1+y^2)]
  calc
    _ ≤ 2*m^2*(y/√(1+y^2)) * (transfer m y * (1/(12*π^2)) * χ 246 y^2) := by gcongr
    _ ≤ 2*m^2*1 * (2*m^2*(2+y) * (1/(12*π^2)) * χ 246 y^2) := by gcongr
    _ = _ := by ring

end UV.EditionParse
