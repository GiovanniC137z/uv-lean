import UV.ZeroCollarBracket
import UV.ZeroCollarDeficit

/-! Discard the inverse-square part of the potential only in the comparison integral. Bound the defect from the angular potential by the scale of its turning region. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x t z : ℝ}

def model (x t r : ℝ) := exp (-t*(x/r^8))
def proxy (x t : ℝ) := free t*(∫ r in (0:ℝ)..1,model x t r)

theorem model_range (hx : 0≤x) (ht : 0≤t) (r : ℝ) : 0≤model x t r ∧ model x t r≤1 :=
  ⟨exp_nonneg _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (by positivity))⟩

theorem model_meas (x t : ℝ) : Measurable (model x t) := by
  unfold model
  fun_prop

theorem model_int (hx : 0≤x) (ht : 0≤t) : IntervalIntegrable (model x t) volume 0 1 :=
  (intervalIntegrable_const (c:=(1:ℝ))).mono_fun' (model_meas _ _).aestronglyMeasurable
    (.of_forall fun r => by
      change ‖model x t r‖≤1
      rw [Real.norm_of_nonneg (model_range hx ht r).1]
      exact (model_range hx ht r).2)

theorem density_product (x t : ℝ) {r : ℝ} (hr : 0<r) :
    density x t r=model x t r*exp (-(t*2/r^2)) := by
  rw [density,if_pos hr,wall,model,←exp_add]
  congr 1
  ring

theorem drop_inverse_square (hx : 0≤x) (ht : 0<t) :
    |proxy x t-simpleTrace x t| ≤ free t*(2*√(t*2)) := by
  have hi := model_int hx ht.le
  have hj : IntervalIntegrable (density x t) volume 0 1 := (density_mono hx ht.le).intervalIntegrable
  have hn (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : density x t r ≤ model x t r := by
    rw [density_product x t hr.1]
    exact mul_le_of_le_one_right (model_range hx ht.le _).1
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  rw [proxy,simpleTrace,←mul_sub,abs_of_nonneg (mul_nonneg (free_pos ht).le
    (sub_nonneg.mpr (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hj hi hn))),
    ←intervalIntegral.integral_sub hi hj]
  apply mul_le_mul_of_nonneg_left _ (free_pos ht).le
  apply barrier_loss (by positivity) (hi.sub hj)
  · exact fun r _ => (sub_le_self _ (density_bounds hx ht.le r).1).trans (model_range hx ht.le _).2
  intro r hr
  have hp : 0<r := lt_trans (by positivity) hr.1
  rw [density_product x t hp]
  have hm := mul_le_mul_of_nonneg_left (exp_defect (t*2/r^2)) (model_range hx ht.le r).1
  rw [mul_sub,mul_one] at hm
  rw [div_pow,Real.sq_sqrt (by positivity)]
  exact hm.trans (mul_le_of_le_one_left (by positivity) (model_range hx ht.le _).2)

theorem proxy_zero (t : ℝ) : proxy 0 t=free t := by simp [proxy,model]

theorem model_deficit (hx : 0≤x) (ht : 0<t) (hz : 0<z) (h : t*x≤z^8) :
    proxy 0 t-proxy x t≤free t*(2*z) := by
  rw [proxy,proxy,←mul_sub,←intervalIntegral.integral_sub (model_int le_rfl ht.le)
    (model_int hx ht.le)]
  apply mul_le_mul_of_nonneg_left _ (free_pos ht).le
  apply barrier_loss hz ((model_int le_rfl ht.le).sub (model_int hx ht.le))
  · exact fun r _ => (sub_le_self _ (model_range hx ht.le r).1).trans
      (model_range le_rfl ht.le _).2
  intro r hr
  have hp := hz.trans hr.1
  simp only [model,zero_div,mul_zero,exp_zero,neg_mul]
  apply (exp_defect _).trans
  calc
    _ = t*x/r^8 := by ring
    _ ≤ z^8/r^8 := div_le_div_of_nonneg_right h (by positivity)
    _ = (z/r)^8 := (div_pow ..).symm
    _ ≤ _ := pow_le_pow_of_le_one (by positivity) ((div_le_one hp).mpr hr.1.le) (by decide)

end UV.QuarticTrace