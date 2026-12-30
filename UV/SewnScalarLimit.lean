import UV.SewnScalarTransverse

/-! The nonzero-displacement transverse limit has the exact positive
coefficient. No assumption on the existence of a UV-regulated moment. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace UV.SewnScalar

def base (κ : ℝ) := sqrt (κ/(2*π))/(4*π)^2
def w (p κ r m t : ℝ) := t^(-p) * exp (-κ*r^2/(2*t)-m^2*t)

theorem w_pos (p κ r m : ℝ) {t : ℝ} (ht : 0 < t) : 0 < w p κ r m t := by
  unfold w
  positivity

theorem w_integrable {κ r p : ℝ} (hk : 0 < κ) (hr : r ≠ 0) (hp : 1 < p) (m : ℝ) :
    IntegrableOn (w p κ r m) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=p-2) (b:=κ*r^2/2)
    (by linarith) le_rfl (by positivity)
  simp only [rpow_one] at hi
  have h := (integrableOn_Ioi_comp_rpow_iff' _ (by norm_num : (-1:ℝ) ≠ 0)).mpr hi
  refine h.mono' (by unfold w; fun_prop) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [norm_of_nonneg (w_pos _ _ _ _ ht).le]
  simp only [smul_eq_mul,← rpow_mul ht.le,← mul_assoc,← rpow_add ht,w]
  rw [show (-1:ℝ)-1+ -1*(p-2) = -p by ring,rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    ((sub_le_self _ (by positivity : 0 ≤ m^2*t)).trans_eq (by ring))) (by positivity)

theorem radial {κ : ℝ} (hk : 0 < κ) (r m : ℝ) {t : ℝ} (ht : 0 < t) :
    carrier m t * normal κ r t = base κ*w (5/2) κ r m t ∧
    t*carrier m t * normal κ r t = base κ*w (3/2) κ r m t := by
  have hs : sqrt (κ/(2*π*t)) = sqrt (κ/(2*π)) / sqrt t := by
    rw [show κ/(2*π*t) = κ/(2*π)/t by ring, sqrt_div (by positivity)]
  have eq : carrier m t * normal κ r t = base κ*w (5/2) κ r m t := by
    unfold carrier normal base w
    rw [hs,Real.sqrt_eq_rpow t,show (-(5/2):ℝ) = -(↑(2:ℕ)+1/2) by norm_num,
      rpow_neg ht.le,rpow_add ht,rpow_natCast,sub_eq_add_neg,exp_add]
    simp only [neg_mul]
    ring
  refine ⟨eq,?_⟩
  rw [mul_assoc,eq,←mul_assoc,mul_comm t,mul_assoc]
  unfold w
  rw [←mul_assoc t,mul_comm t,←rpow_add_one ht.ne']
  norm_num

theorem radial_integrable {κ r : ℝ} (hk : 0 < κ) (hr : r ≠ 0) (m : ℝ) :
    IntegrableOn (fun t => carrier m t * normal κ r t) (Ioi 0) ∧
    IntegrableOn (fun t => t*carrier m t * normal κ r t) (Ioi 0) :=
  ⟨IntegrableOn.congr_fun ((w_integrable hk hr (by norm_num : (1:ℝ)<5/2) m).const_mul (base κ))
    (fun _ ht => (radial hk r m ht).1.symm) measurableSet_Ioi,
   IntegrableOn.congr_fun ((w_integrable hk hr (by norm_num : (1:ℝ)<3/2) m).const_mul (base κ))
    (fun _ ht => (radial hk r m ht).2.symm) measurableSet_Ioi⟩

theorem positive_integral {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    (hf : ∀ t, 0 < t → 0 < f t) : 0 < ∫ t in Ioi (0:ℝ), f t := by
  rw [integral_pos_iff_support_of_nonneg_ae _ hi]
  · rw [Measure.restrict_apply' measurableSet_Ioi,inter_eq_right.mpr
      (show Ioi 0 ⊆ Function.support f from fun t ht => (hf _ ht).ne')]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hf _ ht).le

theorem photon_coefficient {κ r e : ℝ} (hk : 0 < κ) (hr : r ≠ 0) (he : e ≠ 0) (m : ℝ) :
    Tendsto (fun X => X*response κ r m e X) atTop
      (𝓝 (6*e^2*∫ t in Ioi (0:ℝ), carrier m t*normal κ r t)) ∧
    0 < 6*e^2*∫ t in Ioi (0:ℝ), carrier m t*normal κ r t := by
  let J := fun t => carrier m t*normal κ r t
  have hi := (radial_integrable hk hr m).1
  have hp (t : ℝ) (ht : 0 < t) : 0 < J t := by
    dsimp [J,carrier,normal]; positivity
  refine ⟨?_,mul_pos (by positivity) (positive_integral hi hp)⟩
  have hlim : Tendsto (fun X => ∫ t in Ioi (0:ℝ), J t*(t*X*g (t*X)))
      atTop (𝓝 (∫ t in Ioi (0:ℝ), J t*2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => J t*2) ?_ ?_ (hi.mul_const 2) ?_
    · exact .of_forall fun X => (by unfold J carrier normal; fun_prop :
        Measurable (fun t => J t*(t*X*g (t*X)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with X hX
      filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have h := hp t ht
      have htx := mul_nonneg (le_of_lt ht) hX
      rw [norm_of_nonneg (mul_nonneg h.le (mul_nonneg htx (positive _).le))]
      exact mul_le_mul_of_nonneg_left (bounded htx).2 h.le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (mark_limit.comp (tendsto_id.const_mul_atTop ht)).const_mul (J t)
  rw [integral_mul_const] at hlim
  convert hlim.const_mul (3*e^2) using 2
  · unfold response
    rw [mul_left_comm,← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    unfold J
    ring
  · unfold J; ring

end UV.SewnScalar
