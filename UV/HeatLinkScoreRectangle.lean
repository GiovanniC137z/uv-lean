import UV.HeatBulkMixed

/-! Tile a parallelogram to get arbitrary aspect ratios in the mixed difference bound from pure central differences. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {n : ℕ} {V : Cube n → ℝ} {δ : ℝ} (h : Curvature V δ)
include h

def rect (V : Cube n → ℝ) (x a b : Cube n) :=
  V (x+a+b) + V x - V (x+a) - V (x+b)

theorem unit (x a b : Cube n) :
    rect V x a b ≤ δ/2 * (quad a + quad b) := by
  let p := (2:ℝ)⁻¹ • (a+b)
  let q := (2:ℝ)⁻¹ • (a-b)
  have u := (abs_le.mp (h (x+p) p)).2
  have v := (abs_le.mp (h (x+p) q)).1
  rw [show x+p+p=x+a+b by unfold p;module,add_sub_cancel_right] at u
  rw [show x+p+q=x+a by unfold p q;module,show x+p-q=x+b by unfold p q;module] at v
  unfold p at u
  unfold p q at v
  rw [quad_smul] at u v
  unfold rect
  linarith only [u,v,congrArg (δ * ·) (even_quad a b)]

omit h in
theorem strips (a b : Cube n) (c : ℝ) (g : ∀ x, rect V x a b ≤ c)
    (k : ℕ) (x : Cube n) : rect V x ((k:ℝ) • a) b ≤ k*c := by
  induction k with
  | zero => simp only [Nat.cast_zero,zero_smul,add_zero,rect,zero_mul]; linarith
  | succ k ih =>
    have p := g (x + (k:ℝ) • a)
    rw [Nat.cast_succ,add_smul,one_smul,rect,←add_assoc]
    unfold rect at ih p
    linarith only [ih,p]

omit h in
theorem rotate (x a b : Cube n) : rect V x a b = rect V x b a := by
  unfold rect
  rw [add_right_comm x a b]
  ring

theorem grid (x a b : Cube n) (j k : ℕ) (hj : 0 < (j:ℝ)) (hk : 0 < (k:ℝ)) :
    rect V x a b ≤ δ/2 * ((k:ℝ)/j * quad a + ((k:ℝ)/j)⁻¹ * quad b) := by
  let A := (j:ℝ)⁻¹ • a
  let B := (k:ℝ)⁻¹ • b
  have f (y : Cube n) : rect V y B ((j:ℝ) • A) ≤ j * (δ/2 * (quad A + quad B)) := by
    rw [rotate]
    exact strips A B _ (fun z => unit h z A B) j y
  have g := strips B ((j:ℝ) • A) _ f k x
  unfold A B at g
  rw [smul_inv_smul₀ hk.ne',smul_inv_smul₀ hj.ne',rotate,quad_smul,quad_smul] at g
  exact g.trans_eq (by field_simp)

theorem aspect (x a b : Cube n) {r : ℝ} (hr : 0 < r) :
    rect V x a b ≤ δ/2 * (r * quad a + r⁻¹ * quad b) := by
  have f := (tendsto_nat_ceil_mul_div_atTop hr.le).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ge_of_tendsto (((f.mul_const (quad a)).add
    ((f.inv₀ hr.ne').mul_const (quad b))).const_mul (δ/2)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  have p : 0 < (j:ℝ) := by exact_mod_cast hj
  exact grid h x a b j ⌈r*j⌉₊ p (lt_of_lt_of_le (mul_pos hr p) (Nat.le_ceil _))


end UV.HeatBulk.Score
