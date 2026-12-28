import UV.ParityAnalyticPanel

/-! Absolute change of order for the signed phase and the difference
of two heat functions. The large-spectral-parameter cancellation
takes place before integration. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

def ray (x v t : ℝ) := Real.exp (-(v+x)*t)
def melted (b : ℝ → ℝ) (x a : ℝ) (p : ℝ×ℝ) :=
  b p.2*(ray x p.2 p.1-ray a p.2 p.1)

variable {x a v : ℝ} (hx : 0<x) (ha : 0<a) (hv : 0<v)

include hv hx in
theorem ray_int : IntegrableOn (ray x v) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hv hx)) 0

include hv hx in
theorem ray_value : (∫ t in Ioi 0,ray x v t)=(x+v)⁻¹ := by
  unfold ray
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hv hx))]
  rw [mul_zero,Real.exp_zero,neg_div_neg_eq,add_comm v x,one_div]

include hv hx ha

theorem ray_aux (h : x≤a) :
    (∫ t in Ioi 0,|ray x v t-ray a v t|)=|(x+v)⁻¹-(a+v)⁻¹| := by
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      |ray x v t-ray a v t|=ray x v t-ray a v t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (show v+x≤v+a by linarith)) (le_of_lt ht))))
  rw [integral_congr_ae he,integral_sub (ray_int hx hv) (ray_int ha hv),
    ray_value hx hv,ray_value ha hv]
  have hp : (a+v)⁻¹≤(x+v)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (add_pos hx hv) (show x+v≤a+v by linarith)
  exact (abs_of_nonneg (sub_nonneg.mpr hp)).symm

theorem ray_abs :
    (∫ t in Ioi 0,|ray x v t-ray a v t|)=|(x+v)⁻¹-(a+v)⁻¹| := by
  rcases le_total x a with h|h
  · exact ray_aux hx ha hv h
  simpa only [abs_sub_comm (ray a v _) (ray x v _),abs_sub_comm (a+v)⁻¹ (x+v)⁻¹] using
    ray_aux ha hx hv h

theorem melted_fibre (b : ℝ → ℝ) :
    ((∫ t in Ioi 0,melted b x a (t,v) : ℝ):ℂ)=resolvent b x a v := by
  simp only [melted,integral_const_mul,integral_sub (ray_int hx hv) (ray_int ha hv),
    ray_value hx hv,ray_value ha hv,resolvent]
  push_cast
  rfl

theorem melted_norm (b : ℝ → ℝ) :
    (∫ t in Ioi 0,‖melted b x a (t,v)‖)=‖resolvent b x a v‖ := by
  have he : resolvent b x a v= ((b v*((x+v)⁻¹-(a+v)⁻¹):ℝ):ℂ) := by simp [resolvent]
  simp only [melted,Real.norm_eq_abs,abs_mul,integral_const_mul,ray_abs hx ha hv,he,
    Complex.norm_real]

end UV.ParityFinish
