import UV.MagneticRateSum

/-! Dominated short-time limit for the actual heat trace and absolute
proper-time integrability of each higher magnetic coefficient. -/

noncomputable section
open Real Set Filter MeasureTheory UV.ContinueNormalHolonomy UV.QuarticTrace
open scoped Topology ENNReal InnerProductSpace
namespace UV.HorizontalField

set_option maxHeartbeats 1200000


variable (m : Medium) {b B t : ℝ}

theorem ordered_tr_meas (n : ℕ) :
    AEStronglyMeasurable (fun t => tr (ordered m.W n t)) unitTime := by
  letI := mode_countable
  let f (s : Finset ModeIndex) (t : ℝ) := ∑ i∈s,entry (ordered m.W n t) i
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ModeIndex)) (f:=f)
  · intro s
    have h := (ordered_bounds m.norm_le n).1.mono
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self)
    have hc (i : ModeIndex) : Continuous (fun A : NOp => entry A i) := by
      unfold entry
      fun_prop
    have hh : ContinuousOn (f s) (Ioo 0 1) :=
      continuousOn_finset_sum _ fun i _ => (hc i).comp_continuousOn h
    exact hh.aestronglyMeasurable measurableSet_Ioo
  obtain ⟨_,_,hb⟩ := trace_est m zero_lt_one
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
  exact (hb t ht.1 ht.2.le n).1.of_norm.hasSum

theorem trace_meas (k : ℕ) :
    AEStronglyMeasurable (fun t => t⁻¹ • traceCoefficient m k t) unitTime := by
  have h : AEStronglyMeasurable (traceWord m k) unitTime := by
    unfold traceWord word
    exact Finset.aestronglyMeasurable_fun_sum _ fun n _ =>
      (ordered_tr_meas m n).const_smul _
  exact measurable_id.inv.aestronglyMeasurable.smul
    ((measurable_const.mul (measurable_id.pow_const k)).aestronglyMeasurable.smul h)

theorem coefficient_bound (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (k : ℕ) :
    ‖traceCoefficient m k t‖ ≤ |analyticLoss.coeff k| * t^k * (B/t*(m.M+m.D)^k) := by
  rw [traceCoefficient,norm_smul,norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg
    (pow_nonneg ht.le k)]
  exact mul_le_mul_of_nonneg_left (traceWord_bound m h k) (by positivity)

theorem higher_integrable (k : ℕ) (hk : 2≤k) :
    IntegrableOn (fun t => t⁻¹ • traceCoefficient m k t) (Ioo 0 1) := by
  obtain ⟨C,hc,h⟩ := trace_est m zero_lt_one
  have hp := m.center
  have hd := m.pos
  apply (integrable_const (|analyticLoss.coeff k| * C*(m.M+m.D)^k) (μ:=unitTime)).mono'
    (trace_meas m k)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
  have ht' := ht.1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht'.le)]
  apply (mul_le_mul_of_nonneg_left (coefficient_bound m ht' (h t ht' ht.2.le) k)
    (inv_nonneg.mpr ht'.le)).trans
  have he := pow_le_pow_of_le_one ht'.le ht.2.le hk
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (abs_nonneg (analyticLoss.coeff k)))
    (by positivity : 0≤C/t*(m.M+m.D)^k)) (inv_nonneg.mpr ht'.le)).trans_eq (by field_simp)

def scaledTerm (m : Medium) (b t : ℝ) (k : ℕ) : ℂ :=
  t • (b^(k+2) • traceCoefficient m k t)

def fieldMajor (m : Medium) (b C t : ℝ) (k : ℕ) :=
  b^2*C*‖(|b| * (t*(m.M+m.D)))^k*analyticLoss.coeff k‖

theorem scaled_est (ht : 0<t)
    (h : ∀ n,dominates (ordered m.W n t) (B/t*m.D^n)) (b : ℝ) (k : ℕ) :
    ‖scaledTerm m b t k‖ ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  rw [scaledTerm,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,norm_pow,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (coefficient_bound m ht h k) (pow_nonneg (abs_nonneg b) _)) ht.le).trans_eq
  rw [fieldMajor,norm_mul,Real.norm_of_nonneg (by positivity :
    0≤(|b| * (t*(m.M+m.D)))^k),Real.norm_eq_abs,mul_pow,mul_pow,pow_add,sq_abs]
  field_simp

theorem fieldMajor_mono (b : ℝ) (hB : 0<B) {s : ℝ} (hs : 0<s) (hst : s≤t) (k : ℕ) :
    fieldMajor m b B s k ≤ fieldMajor m b B t k := by
  have hp := m.center
  have hd := m.pos
  have ht := hs.trans_le hst
  unfold fieldMajor
  rw [norm_mul,norm_mul _ (analyticLoss.coeff k),
    Real.norm_of_nonneg (by positivity : 0≤(|b| * (s*(m.M+m.D)))^k),
    Real.norm_of_nonneg (by positivity : 0≤(|b| * (t*(m.M+m.D)))^k)]
  gcongr

theorem scaled_term_limit (b : ℝ) (k : ℕ) :
    Tendsto (fun t : ℝ => scaledTerm m b t k) (𝓝[>] 0)
      (𝓝 (if k=0 then ((b^2/(60*(4*π)^2):ℝ):ℂ) else 0)) := by
  by_cases hk : k=0
  · subst k
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((multiplicity shiftBasis).const_mul (b^2*scalarMagneticQuadratic))
    rw [if_pos rfl,show b^2/(60*(4*π)^2)=b^2*scalarMagneticQuadratic*(1/10) by
      unfold scalarMagneticQuadratic;ring]
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [scaledTerm,traceCoefficient,traceWord_zero m ht,analyticLoss.leading,
      Function.comp_apply,pow_zero,mul_one,zero_add,Complex.real_smul,Complex.ofReal_mul,mult]
    ring
  rw [if_neg hk]
  obtain ⟨C,_,h⟩ := trace_est m zero_lt_one
  have hc : Continuous (fun t => fieldMajor m b C t k) := by unfold fieldMajor;fun_prop
  have hz : fieldMajor m b C 0 k=0 := by simp [fieldMajor,zero_pow hk]
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  rw [hz] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact scaled_est m ht.1 (h t ht.1 ht.2.le) b k

theorem full_short_time (b : ℝ) :
    Tendsto (fun t : ℝ => t • tr (lossOp m b t)) (𝓝[>] 0)
      (𝓝 ((b^2/(60*(4*π)^2):ℝ):ℂ)) := by
  obtain ⟨C,hC,h⟩ := trace_est m zero_lt_one
  have hc : Continuous (fun t : ℝ => |b*(t*(m.M+m.D))|) := by fun_prop
  have hδ : ∀ᶠ t : ℝ in 𝓝[>] 0, |b*(t*(m.M+m.D))|<analyticLoss.radius :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using analyticLoss.pos))
  obtain ⟨τ,hτ,hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and hδ).exists
  have hτ' : 0<τ := hτ
  have hb' : |(|b| * (τ*(m.M+m.D)))| < analyticLoss.radius := by
    rw [abs_mul,abs_abs]
    rwa [abs_mul] at hb
  have hs := (analyticLoss.series _ hb').summable.norm.mul_left (b^2*C)
  have hl : Tendsto (fun t => ∑' k,scaledTerm m b t k) (𝓝[>] 0)
      (𝓝 (∑' k : ℕ,if k=0 then ((b^2/(60*(4*π)^2):ℝ):ℂ) else 0)) := by
    apply tendsto_tsum_of_dominated_convergence hs (scaled_term_limit m b)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT hτ'] with t ht hu k
    exact (scaled_est m ht.1 (h t ht.1 ht.2.le) b k).trans
      (fieldMajor_mono m b hC ht.1 hu.2.le k)
  simp at hl
  push_cast
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,hδ] with t ht hbt
  exact ((horizontal_series m ht hbt).const_smul t).tsum_eq

end UV.HorizontalField
