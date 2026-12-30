import UV.SewnScalarLimit
import UV.ContinueNormalWindingLoop

/-! Both photon ends use the same normal distance. The changes of variables
include the four-dimensional Fourier normalization and the time Jacobian. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace UV.SewnScalar

def mark (t : ℝ) (u : V) := exp (-2*‖u‖) * g (t*‖u‖^2)
def innerCost (t : ℝ) := ∫ u, mark t u
def cost (κ a : ℝ) := ∫ v in Ioi (0:ℝ), w (3/2) κ 1 a v * innerCost v

def sewing (κ r m e : ℝ) :=
  (∫ q : V, exp (-2*r*‖q‖) * response κ r m e (‖q‖^2))/(2*π)^4

theorem time_change {κ r : ℝ} (hk : 0 < κ) (hr : 0 < r) (m e : ℝ) (u : V) :
    response κ r m e (‖r⁻¹ • u‖^2) =
      (3*e^2*base κ/r) * ∫ v in Ioi (0:ℝ), w (3/2) κ 1 (m*r) v * g (v*‖u‖^2) := by
  let f := fun t => t*carrier m t*normal κ r t*g (t*‖r⁻¹ • u‖^2)
  have s := integral_comp_mul_left_Ioi f 0 (sq_pos_of_pos hr)
  rw [mul_zero,smul_eq_mul,← div_eq_inv_mul] at s
  change 3*e^2 * (∫ t in Ioi (0:ℝ), f t) = _
  rw [← (eq_div_iff (sq_pos_of_pos hr).ne').mp s,mul_comm _ (r^2),← mul_assoc,
    ← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change 0 < v at hv
  have id1 : r^2*v*‖r⁻¹ • u‖^2 = v*‖u‖^2 := by
    rw [norm_smul,norm_inv,norm_of_nonneg hr.le]; field_simp
  have id2 : w (3/2) κ r m (r^2*v) = (r^3)⁻¹ * w (3/2) κ 1 (m*r) v := by
    unfold w
    rw [mul_rpow (sq_nonneg r) hv.le,← rpow_natCast_mul hr.le,
      show (↑(2:ℕ):ℝ)* -(3/2) = -↑(3:ℕ) by norm_num,rpow_neg hr.le,rpow_natCast,
      mul_assoc,show -κ*r^2/(2*(r^2*v))-m^2*(r^2*v) = -κ*1^2/(2*v)-(m*r)^2*v by
        field_simp]
  dsimp only [f]
  rw [id1,(radial hk r m (mul_pos (sq_pos_of_pos hr) hv)).2,id2]
  field_simp

theorem mark_bound {t : ℝ} (ht : 0 < t) (u : V) :
    0 < mark t u ∧ mark t u ≤ exp (-2*‖u‖) := by
  refine ⟨mul_pos (exp_pos _) (positive _),mul_le_of_le_one_right (exp_pos _).le ?_⟩
  exact (bounded (mul_nonneg ht.le (sq_nonneg ‖u‖))).1.trans (by norm_num)

theorem inner_positive {t : ℝ} (ht : 0 < t) : 0 < innerCost t := by
  have hi : Integrable (mark t) := by
    refine (normal_carrier_exponential (by norm_num : (0:ℝ)<2)).mono'
      (by unfold mark; fun_prop) (.of_forall fun u => ?_)
    rw [norm_of_nonneg (mark_bound ht u).1.le]
    exact (mark_bound ht u).2
  have hn : 0 ≤ᵐ[volume] mark t := .of_forall fun u => (mark_bound ht u).1.le
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  rw [show Function.support (mark t) = univ from eq_univ_of_forall
    fun u => (mark_bound ht u).1.ne']
  exact isOpen_univ.measure_pos _ univ_nonempty

theorem joint_integrable {κ : ℝ} (hk : 0 < κ) (a : ℝ) :
    Integrable (Function.uncurry fun u : V => fun v : ℝ => w (3/2) κ 1 a v * mark v u)
      (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
  refine ((normal_carrier_exponential (by norm_num : (0:ℝ) < 2)).mul_prod
    (w_integrable hk one_ne_zero (by norm_num : (1:ℝ) < 3/2) a)).mono'
    (by unfold Function.uncurry mark w; fun_prop) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi)] with z hz
  have hh := (mark_bound (show 0 < z.2 from hz) z.1)
  have hw := (w_pos (3/2) κ 1 a (show 0 < z.2 from hz))
  simp only [Function.uncurry]
  rw [norm_of_nonneg (mul_pos hw hh.1).le,mul_comm]
  exact mul_le_mul_of_nonneg_right hh.2 hw.le

theorem harmonic_cost {κ r : ℝ} (hk : 0 < κ) (hr : 0 < r) (m e : ℝ) :
    sewing κ r m e =
      (3*e^2*base κ/(2*π)^4) * (r^5)⁻¹ * cost κ (m*r) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun q : V => exp (-2*r*‖q‖)*response κ r m e (‖q‖^2)) hr.le
  rw [show Module.finrank ℝ V = 4 by simp [V,ScalarMomentum],smul_eq_mul] at h
  have id1 (u : V) : exp (-2*r*‖r⁻¹ • u‖)*response κ r m e (‖r⁻¹ • u‖^2) =
      (3*e^2*base κ/r)*(∫ v in Ioi (0:ℝ), w (3/2) κ 1 (m*r) v * mark v u) := by
    rw [time_change hk hr,norm_smul,norm_inv,norm_of_nonneg hr.le,
      show -2*r*(r⁻¹*‖u‖) = -2*‖u‖ by field_simp,mul_left_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with v
    unfold mark
    ring
  simp_rw [id1] at h
  rw [integral_const_mul,integral_integral_swap (joint_integrable hk (m*r))] at h
  simp_rw [integral_const_mul] at h
  unfold sewing cost innerCost
  rw [← (div_eq_iff (pow_ne_zero 4 hr.ne')).mpr (h.trans (mul_comm _ _))]
  field_simp

end UV.SewnScalar
