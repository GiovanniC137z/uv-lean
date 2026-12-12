import UV.HeatLinkSoftNovResolvent
import UV.CompletionWeightedRadialMoments

/-! Scalar absorption in the inverse moment bootstrap and the exact
noncommutative resolvent remainder for a massive background. -/
noncomputable section
namespace UV

theorem radial_cubic_absorption {B r t : ℝ} (hb : 0 < B) (hr : 0 < r) (ht : 0 ≤ t) :
    t^2/4*(r⁻¹)^2 ≤ B^2/2*(r⁻¹)^6 + t^3/B := by
  let x := (r⁻¹)^2
  have hx : 0 ≤ x := sq_nonneg _
  have split : (r⁻¹)^6 = x^3 := by unfold x; ring
  rw [split]
  change t^2/4*x ≤ _
  rcases le_total (B*x) t with h | h
  · have p : t^2/4*x ≤ t^3/B := by
      rw [le_div_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t),pow_nonneg ht 3]
    exact p.trans (le_add_of_nonneg_left (by positivity))
  · have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 2) hx
    nlinarith [show 0 ≤ B^2*x^3 by positivity,show 0 ≤ t^3/B by positivity]

theorem magnetic_resolvent_remainder {A : Type*} [Ring A] [Algebra ℝ A]
    (R T : A) {v : ℝ} (hv : v ≠ 0)
    (left : (v • (1:A) + T)*R = 1) (right : R*(v • (1:A) + T) = 1) :
    R - v⁻¹ • (1:A) = -(v⁻¹^2) • T + v⁻¹^2 • (T*R*T) := by
  rw [add_mul,smul_mul_assoc,one_mul] at left
  rw [mul_add,mul_smul_comm,mul_one] at right
  have h : R - v⁻¹ • (1:A) = -v⁻¹ • (R*T) := by
    rw [←right,smul_add,inv_smul_smul₀ hv,neg_smul]
    abel
  have t : R*T = v⁻¹ • T - v⁻¹ • (T*R*T) := by
    have g := congrArg (fun z : A => z*T) left
    simp only [add_mul,smul_mul_assoc,one_mul] at g
    have u := congrArg (fun z : A => v⁻¹ • z) g
    simp only [smul_add,inv_smul_smul₀ hv] at u
    exact eq_sub_of_add_eq u
  rw [h,t,smul_sub,smul_smul,smul_smul,neg_mul,sq,neg_smul,neg_smul,sub_neg_eq_add]

end UV
