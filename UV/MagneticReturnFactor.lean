import UV.MagneticReturnCardinal

/-! Bounds survive both orders of source differentiation. -/
noncomputable section
open Set Filter Real MeasureTheory Bornology
open scoped Topology
namespace UV.MagneticReturn

def f (x : ℝ) := (card x)⁻¹
def f1 (x : ℝ) := -(card1 x) / (card x)^2
def f2 (x : ℝ) := 2*(card1 x)^2/(card x)^3 - card2 x/(card x)^2

theorem factor_origin : f 0 = 1 ∧ f1 0 = 0 ∧ f2 0 = -1/3 := by
  norm_num [f,f1,f2,card_zero.1,card_zero.2.1,card_zero.2.2]

theorem ratio {x : ℝ} (hx : x ≠ 0) : f x = x/sinh x := by
  rw [f,card_closed hx,inv_div]

theorem factor_jet (x : ℝ) :
    HasDerivAt f (f1 x) x ∧ HasDerivAt f1 (f2 x) x := by
  have h := (card_pos x).ne'
  have d := card_jet x
  refine ⟨d.1.inv h,?_⟩
  convert d.2.neg.div (d.1.pow 2) (pow_ne_zero _ h) using 1
  unfold f2
  simp only [Pi.pow_apply,Pi.neg_apply]
  field_simp
  ring

theorem factor_continuity : Continuous f ∧ Continuous f1 ∧ Continuous f2 := by
  have h0 : Continuous card := continuous_iff_continuousAt.mpr (fun x => (card_jet x).1.continuousAt)
  have h1 : Continuous card1 := continuous_iff_continuousAt.mpr (fun x => (card_jet x).2.continuousAt)
  have h2 : Continuous card2 := avg_continuous (F:=fun x t => t^2*cosh (t*x)) (by unfold Function.uncurry; fun_prop)
  refine ⟨h0.inv₀ (fun x => (card_pos x).ne'), h1.neg.div (h0.pow 2)
    (fun x => pow_ne_zero _ (card_pos x).ne'),?_⟩
  exact ((continuous_const.mul (h1.pow 2)).div (h0.pow 3)
      (fun x => pow_ne_zero _ (card_pos x).ne')).sub
    (h2.div (h0.pow 2) (fun x => pow_ne_zero _ (card_pos x).ne'))

theorem factor_bounds (x : ℝ) : 0 < f x ∧ f x ≤ 1 ∧ |f1 x| ≤ f x ∧ |f2 x| ≤ 3*f x := by
  have p := card_pos x
  obtain ⟨b,c⟩ := card_bounds x
  refine ⟨inv_pos.mpr p,inv_le_one_of_one_le₀ (card_ge x),?_,?_⟩
  · rw [f1,f,abs_div,abs_neg,abs_of_pos (by positivity : 0 < (card x)^2)]
    refine (div_le_div_of_nonneg_right b (sq_nonneg _)).trans_eq ?_
    field_simp
  unfold f2 f
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(card1 x)^2/(card x)^3),abs_div,
    abs_of_pos (by positivity : 0 < (card x)^2)]
  have j := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at j
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (card x)^3))
    (div_le_div_of_nonneg_right c (sq_nonneg _))).trans_eq ?_
  field_simp
  ring

end UV.MagneticReturn
