import UV.ZeroCollarScale
import UV.ZeroCollarSlope

/-! The comparison density obeys the same convexity inequalities as the exact radial trace. Its difference at the origin defines a sublinear angular deficit. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

def approx (s x : ℝ) := s^3*proxy x (s^8)

variable {x y t s : ℝ}

theorem proxy_bounds (ht : 0<t) (hx : 0≤x) :
    0≤proxy x t ∧ proxy x t≤free t*exp (-t*x) := by
  have hi := model_int hx ht.le
  constructor
  · exact mul_nonneg (free_pos ht).le (intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => exp_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (free_pos ht).le
  have hu (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : model x t r≤exp (-t*x) := by
    have hp := hr.1
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ht.le)
    exact (le_div_iff₀ (by positivity : 0<r^8)).mpr
      (mul_le_of_le_one_right hx (pow_le_one₀ hp.le hr.2.le))
  exact (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hi intervalIntegrable_const hu).trans_eq
    (by simp)

theorem proxy_decreases (ht : 0<t) (hx : 0≤x) (hy : x≤y) : proxy y t≤proxy x t := by
  apply mul_le_mul_of_nonneg_left _ (free_pos ht).le
  exact intervalIntegral.integral_mono_on zero_le_one (model_int (hx.trans hy) ht.le)
    (model_int hx ht.le) fun _ _ => exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hy (by positivity))
        (neg_nonpos.mpr ht.le))

theorem approx_bend (hs : 0<s) : Bend (approx s) := by
  intro x y a b hx hy ha hb hab
  let t := s^8
  have ht : 0<t := by positivity
  have hm (r : ℝ) : model (a*x+b*y) t r≤a*model x t r+b*model y t r := by
    have h := convexOn_exp.2 (mem_univ (-t*(x/r^8))) (mem_univ (-t*(y/r^8))) ha.le hb.le hab
    simp only [smul_eq_mul] at h
    apply le_trans _ h
    apply exp_le_exp.mpr
    exact le_of_eq (by ring)
  have hi := ((model_int hx ht.le).const_mul a).add ((model_int hy ht.le).const_mul b)
  have he := intervalIntegral.integral_mono_on zero_le_one
    (model_int (by positivity : 0≤a*x+b*y) ht.le) hi (fun r _ => hm r)
  rw [intervalIntegral.integral_add ((model_int hx ht.le).const_mul _)
    ((model_int hy ht.le).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (free_pos ht).le) (pow_nonneg hs.le 3)).trans_eq
  unfold approx proxy t
  ring

theorem approx_deficit (hs : 0<s) {j : ℝ} (hj : 1≤j) :
    approx s 0-approx s (j^2)≤2*√j := by
  have hp : 0<j := by linarith
  have hz : s^8*j^2≤(s*√j)^8 := by
    rw [mul_pow,show (√j)^8=((√j)^2)^4 by ring,sq_sqrt hp.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (by decide : (2:ℕ)≤4))
      (by positivity)
  rw [approx,approx,←mul_sub]
  apply (mul_le_mul_of_nonneg_left (model_deficit (sq_nonneg j) (by positivity)
    (by positivity) hz) (pow_nonneg hs.le 3)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (free_scale_bound hs)
    (by positivity : 0≤2*(s*√j))) (pow_nonneg hs.le 3)).trans_eq
  field_simp <;> ring

end UV.QuarticTrace