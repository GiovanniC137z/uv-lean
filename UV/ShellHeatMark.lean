import UV.ShellHeatSup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace UV.ShellHeat
open MeasureTheory Set Metric Filter Real
open scoped Topology RealInnerProductSpace

variable {n j : ℕ} (K : Neumann n) (i : Fin n) {s u a b : ℝ} {x z : V n}

def h (u : ℝ) := u*(1-u)
theorem hpos (hu : u ∈ Ioo (0:ℝ) 1) : 0 < h u := mul_pos hu.1 (sub_pos.mpr hu.2)
theorem hle (hu : u ∈ Ioo (0:ℝ) 1) : h u ≤ 1 :=
  (mul_le_of_le_one_right hu.1.le (by linarith [hu.1] : 1-u ≤ 1)).trans hu.2.le

def mark (j : ℕ) (x z : V n) := sin ((z i-x i)/2) ^ (2*j)
theorem mark_nonneg : 0 ≤ mark i j x z := by
  unfold mark
  rw [pow_mul]
  positivity

theorem mark_le : mark i j x z ≤ (‖z-x‖^2)^j := by
  unfold mark
  rw [pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  apply sq_le_sq.mpr
  have h₁ : |z i-x i| ≤ ‖z-x‖ := PiLp.norm_apply_le (z-x) i
  rw [abs_norm]
  apply abs_sin_le_abs.trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [norm_nonneg (z-x)]

def integrand (j : ℕ) (a b : ℝ) (x z : V n) :=
  K.p a x z * K.p b x z * mark i j x z
def rowMark (j : ℕ) (a b : ℝ) (x : V n) :=
  ∫ z, integrand K i j a b x z ∂μ n
def M (j : ℕ) (a b : ℝ) := ∫ x, rowMark K i j a b x ∂μ n

theorem row_meas (j : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × V n => rowMark K i j p.1.1 p.1.2 p.2) := by
  unfold rowMark
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f:=fun p : ((ℝ × ℝ) × V n) × V n =>
    integrand K i j p.1.1.1 p.1.1.2 p.1.2 p.2)
  have hp := K.measurable
  unfold integrand mark
  apply Measurable.stronglyMeasurable
  exact ((hp.comp (by fun_prop : Measurable (fun p : ((ℝ × ℝ) × V n) × V n =>
    (p.1.1.1,p.1.2,p.2)))).mul (hp.comp (by fun_prop : Measurable
    (fun p : ((ℝ × ℝ) × V n) × V n => (p.1.1.2,p.1.2,p.2))))).mul (by fun_prop)

theorem M_meas (j : ℕ) : Measurable (Function.uncurry (M K i j)) :=
  (row_meas K i j).stronglyMeasurable.integral_prod_right'.measurable

theorem int_mark (ha : 0 < a) (hb : 0 < b) (j : ℕ) (x : V n) :
    Integrable (integrand K i j a b x) (μ n) := by
  apply int
  have hc (t) (ht : 0 < t) : Continuous (K.p t x) :=
    (K.spatial ht).comp (continuous_const.prodMk continuous_id)
  exact ((hc a ha).mul (hc b hb)).mul (by unfold mark; fun_prop)

theorem mark_pos (ha : 0 < a) (hb : 0 < b) :
    0 ≤ integrand K i j a b x z :=
  mul_nonneg (mul_nonneg (K.pos _ ha _ _) (K.pos _ hb _ _)) (mark_nonneg i)

theorem row_pos (ha : 0 < a) (hb : 0 < b) : 0 ≤ rowMark K i j a b x :=
  integral_nonneg (fun _ => mark_pos K i ha hb)

theorem M_pos (ha : 0 < a) (hb : 0 < b) : 0 ≤ M K i j a b :=
  integral_nonneg (fun _ => row_pos K i ha hb)

theorem row_comm (j : ℕ) (a b : ℝ) (x : V n) :
    rowMark K i j a b x = rowMark K i j b a x := by
  simp only [rowMark, integrand, mul_comm (K.p a x _)]

theorem row_bound (j : ℕ) (ha : 0 < a) (hb : 0 < b) (hx : x ∈ B n)
    {D : ℝ} (hd : ∀ z ∈ B n, K.p b x z ≤ D) :
    rowMark K i j a b x ≤ D*((drift n j)^j*a^j) := by
  have hp := (K.pos b hb x x).trans (hd x hx)
  have hl : Continuous (K.p a x) :=
    (K.spatial ha).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun z => K.p a x z * (‖z-x‖^2)^j) (μ n) :=
    int (hl.mul (by fun_prop))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (K.moment hx ha j) hp)
  rw [← integral_const_mul]
  refine integral_mono_ae (int_mark K i ha hb j x) (hi.const_mul D) ?_
  filter_upwards [aeB n] with z hz
  rw [integrand,mul_comm (K.p a x z),mul_assoc]
  exact mul_le_mul (hd z hz)
    (mul_le_mul_of_nonneg_left (mark_le i) (K.pos _ ha _ _))
    (mul_nonneg (K.pos _ ha _ _) (mark_nonneg i)) hp

theorem row_int (j : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (rowMark K i j a b) (μ n) := by
  obtain ⟨D,_,hd⟩ := K.upper (Nat.zero_lt_of_lt i.isLt)
  have hm : Measurable (rowMark K i j a b) :=
    (row_meas K i j).comp ((measurable_const (a:=(a,b))).prodMk measurable_id)
  refine (integrable_const (D*(1+b^(-N n))*((drift n j)^j*a^j))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [aeB n] with x hx
  rw [Real.norm_of_nonneg (row_pos K i ha hb)]
  exact row_bound K i j ha hb hx (hd b hb x hx)

theorem M_return (j : ℕ) (_ha : 0 < a) (hb : 0 < b) :
    M K i j a b = ∫ x, ∫ z, K.p a x z * K.p b z x * |sin ((x i-z i)/2)|^(2*j)
      ∂μ n ∂μ n := by
  apply integral_congr_ae
  filter_upwards [aeB n] with x hx
  apply integral_congr_ae
  filter_upwards [aeB n] with z hz
  rw [integrand,K.sym b hb x hx z hz,mark,show (z i-x i)/2 = -((x i-z i)/2) by ring,
    sin_neg,pow_mul,pow_mul, sq_abs,neg_sq]

end UV.ShellHeat
