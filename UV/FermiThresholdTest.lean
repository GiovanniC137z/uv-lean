import UV.FermiThresholdLimit

/-! Sharp tests from a nonzero limit of a rescaled exponent.
Divergence and convergence both hold independently of the polynomial weight. -/
noncomputable section
open Real Set MeasureTheory Filter UV.FurtherBoundaryCollar
open scoped Topology
namespace UV.Length

def prepared (h c m s b θ p l : ℝ) := l^p * exp (exponent h c m s b θ l)

theorem prepared_meas {h : ℝ} (hh : 0 < h) (c m s b θ p : ℝ) :
    AEStronglyMeasurable (prepared h c m s b θ p) (volume.restrict (Ioi 0)) := by
  have hf : Measurable (fun l : ℝ => -c*l) := by fun_prop
  have he : Measurable (fun l : ℝ => b/l^s) := by fun_prop
  exact (measurable_id.pow_const p).aestronglyMeasurable.mul
    (continuous_exp.comp_aestronglyMeasurable
      ((hf.aestronglyMeasurable.add (measurable_log hh m θ)).sub he.aestronglyMeasurable))

theorem prepared_tail {h c b δ : ℝ} (hh : 0 < h) (hc : 0 < c) (hb : 0 < b)
    (hδ : 0 < δ) (m s θ p : ℝ) :
    IntegrableOn (prepared h c m s b θ p) (Ioi δ) := by
  let q := max p 0
  have hq : -1 < q := lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (le_max_right _ _)
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hq le_rfl hc
  simp only [rpow_one] at hi
  have sub := Ioi_subset_Ioi hδ.le
  refine ((hi.mono_set sub).const_mul (δ^(p-q)*exp (logTrace h δ m θ))).mono'
    ((prepared_meas hh _ _ _ _ _ _).mono_measure (Measure.restrict_mono sub le_rfl)) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi δ) measurableSet_Ioi] with l hl
  have hl0 : 0 < l := hδ.trans hl
  rw [prepared,norm_of_nonneg (by positivity),mul_mul_mul_comm,mul_comm (exp _),← exp_add]
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · have hp := rpow_le_rpow_of_nonpos hδ (le_of_lt hl) (sub_nonpos.mpr (le_max_left p 0))
    calc
      l^p = l^(p-q)*l^q := by rw [← rpow_add hl0,sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  unfold exponent
  linarith [length_antitone hh hδ (le_of_lt hl) m θ,show 0 < b/l^s by positivity]

theorem negative_limit {h c m s b θ a d : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hb : 0 < b) (ha : 0 < a) (hd : d < 0) (p : ℝ)
    (he : Tendsto (fun l : ℝ => l^a * exponent h c m s b θ l) (𝓝[>] 0) (𝓝 d)) :
    IntegrableOn (prepared h c m s b θ p) (Ioi 0) := by
  obtain ⟨δ,hδ,hL⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (he.eventually_lt_const (show d < d/2 by linarith))
  rw [←Ioc_union_Ioi_eq_Ioi hδ.le]
  refine IntegrableOn.union ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr ?_)
    (prepared_tail hh hc hb hδ m s θ p)
  have ha' := stretched_exponential_integrableOn (T:=δ) ha (by linarith : 0 < -(d/2)) (-p)
  rw [neg_neg,neg_neg] at ha'
  refine ((integrableOn_Ioc_iff_integrableOn_Ioo).mp ha').mono'
    ((prepared_meas hh _ _ _ _ _ _).mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ?_
  filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) δ) measurableSet_Ioo] with l hl
  have hl0 := hl.1
  rw [prepared,norm_of_nonneg (by positivity),rpow_neg hl0.le,←div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((le_div_iff₀' (rpow_pos_of_pos hl0 a)).mpr
    (hL hl).le)) (rpow_nonneg hl0.le _)

theorem positive_limit {F : ℝ → ℝ} {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (p : ℝ)
    (he : Tendsto (fun l : ℝ => l^a * F l) (𝓝[>] 0) (𝓝 d)) :
    ¬ IntegrableOn (fun l => l^p*exp (F l)) (Ioi (0:ℝ)) := by
  intro hi
  obtain ⟨δ,hδ,hL⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    (he.eventually_const_lt (show d/2 < d by linarith))
  obtain ⟨A,hA,ha'⟩ := stretched_exponential_absorbs_power (T:=δ) ha (half_pos hd) (1+p)
  suffices H : IntegrableOn (fun l : ℝ => l^(-1:ℝ)) (Ioo 0 δ) by
    exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp H)
  refine ((hi.mono_set Ioo_subset_Ioi_self).const_mul A).mono'
    ((measurable_id.pow_const (-1:ℝ)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) δ) measurableSet_Ioo] with l hl
  have hl0 := hl.1
  have e : d/2*l^(-a) ≤ F l := by
    rw [rpow_neg hl0.le,←div_eq_mul_inv,div_le_iff₀' (rpow_pos_of_pos hl0 _)]
    exact (hL hl).le
  rw [norm_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha' l ⟨hl0,hl.2.le⟩)
    (by positivity : 0 ≤ l^p * exp (F l)))
  rw [mul_mul_mul_comm,←rpow_add hl0,←exp_add,show -(1+p)+p = -1 by ring]
  exact le_mul_of_one_le_right (rpow_nonneg hl0.le _) (one_le_exp_iff.mpr (by linarith))

end UV.Length
