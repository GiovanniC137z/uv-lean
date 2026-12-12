import UV.LocalFinishLaws
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Survival weights for the random mass shift. We use extended integrals
before any finiteness assumption on the logarithmic moment. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

/-- Layer cake with a test kernel. Strict survival also handles mass atoms. -/
theorem survival (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*f v) =
    ∫⁻ T, (∫⁻ v in Ioo 0 T,f v) ∂μ := by
  let g := fun (p : ℝ × ℝ) => {q : ℝ × ℝ | q.1<q.2}.indicator
    (fun q => f q.1) p
  have hg : Measurable g := (hf.comp measurable_fst).indicator
    (measurableSet_lt measurable_fst measurable_snd)
  trans ∫⁻ v in Ioi (0:ℝ),∫⁻ T,g (v,T) ∂μ
  · apply lintegral_congr; intro v
    change _ = ∫⁻ T, (Ioi v).indicator (fun _ => f v) T ∂μ
    rw [lintegral_indicator measurableSet_Ioi,setLIntegral_const,mul_comm]
  rw [lintegral_lintegral_swap (f := fun v T => g (v,T)) hg.aemeasurable]
  apply lintegral_congr; intro T
  change (∫⁻ v in Ioi (0:ℝ), (Iio T).indicator f v) = _
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio]

private theorem survival_avg {f : ℝ → ℝ} (mf : Measurable f)
    (hf : ∀ v, 0≤v → 0≤f v) (cf : ContinuousOn f (Ici 0))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T) :
    (∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*ENNReal.ofReal (f v)) =
    ∫⁻ T,ENNReal.ofReal (∫ v in (0:ℝ)..T,f v) ∂μ := by
  rw [survival μ _ mf.ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hp] with T hT
  have hi : IntegrableOn f (Ioo 0 T) :=
    (cf.mono Icc_subset_Ici_self |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [intervalIntegral.integral_of_le hT,←setIntegral_congr_set Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact hf v hv.1.le

theorem stopping_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T)
    {x t : ℝ} (hx : 0<x) (ht : 0<t) :
    ((∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*ENNReal.ofReal (1/(x+v))) =
      ∫⁻ T,ENNReal.ofReal (log (1+T/x)) ∂μ) ∧
    ((∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*ENNReal.ofReal (t*exp (-(t*v)))) =
      ∫⁻ T,ENNReal.ofReal (1-exp (-(t*T))) ∂μ) := by
  constructor
  · refine (survival_avg (f:= fun v => 1/(x+v)) (by fun_prop)
      (fun v hv => by positivity) ?_ μ hp).trans ?_
    · exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun v hv =>
        (add_pos_of_pos_of_nonneg hx hv).ne'
    apply lintegral_congr_ae
    filter_upwards [hp] with T hT
    rw [intervalIntegral.integral_comp_add_left (fun v => 1/v), add_zero,
      integral_one_div_of_pos hx (by positivity),add_div,div_self hx.ne']
  · refine (survival_avg (f:= fun v => t*exp (-(t*v))) (by fun_prop)
      (fun v _ => by positivity) (by fun_prop) μ hp).trans ?_
    apply lintegral_congr; intro T
    simp only [←neg_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left exp
      (neg_ne_zero.mpr ht.ne'),integral_exp,mul_zero,exp_zero,smul_eq_mul]
    congr 1
    field_simp
    ring

def capLog (z b T : ℝ) := log (1+min b T/z)
def actionChange (z a b T : ℝ) := (capLog z b T - capLog z a T)/2

private theorem cap_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T)
    {z b : ℝ} (hz : 0<z) (hb : 0≤b) : Integrable (capLog z b) μ := by
  apply (integrable_const (log (1+b/z))).mono' (by
    apply Measurable.aestronglyMeasurable; unfold capLog; fun_prop)
  filter_upwards [hp] with T hT
  have h0 : 0≤min b T := le_min hb hT
  rw [capLog,norm_of_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity)))]
  exact log_le_log (by positivity) (add_le_add_left (div_le_div_of_nonneg_right
    (min_le_left _ _) hz.le) _)

theorem transport {z a b T : ℝ} (hz : 0<z) (ha : 0≤a) (hab : a≤b) (ht : 0≤T) :
    exp (-(actionChange z a b T)) = √((z+min a T)/(z+min b T)) := by
  have hA := le_min ha ht
  have hB := le_min (ha.trans hab) ht
  unfold actionChange capLog
  rw [←neg_div,neg_sub,exp_half,exp_sub,exp_log (by positivity),exp_log (by positivity)]
  congr 1
  field_simp

private theorem step_sq {z a b T : ℝ} (hz : 0<z) (ha : 0≤a) (hab : a≤b) (ht : 0≤T) :
    0≤actionChange z a b T ∧
    actionChange z a b T ^ 2 ≤ (b-a)/4*(1/(z+a)-1/(z+b)) := by
  let A := min a T
  let B := min b T
  have hA : 0≤A := le_min ha ht
  have hB : 0≤B := le_min (ha.trans hab) ht
  have h : 0≤actionChange z a b T := by
    apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr
    exact log_le_log (by positivity) (add_le_add_left
      (div_le_div_of_nonneg_right (min_le_min_right _ hab) hz.le) _)
  refine ⟨h,?_⟩
  by_cases ht' : T≤a
  · simp only [actionChange,capLog,min_eq_right ht',min_eq_right (ht'.trans hab),sub_self,
      zero_div,zero_pow (by decide : (2:ℕ)≠0)]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hA' : A=a := min_eq_left (le_of_not_ge ht')
  let x := actionChange z a b T
  have he : exp (-x)^2 = (z+a)/(z+B) := by
    rw [show x=actionChange z a b T from rfl,transport hz ha hab ht,Real.sq_sqrt (by positivity)]
    rw [show min a T=a from hA']
  have he' : exp x^2 = (z+B)/(z+a) := by
    rw [exp_neg,inv_pow] at he
    rw [←inv_div,←he,inv_inv]
  have he'' : exp x*exp (-x)=1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have hs : sinh x ^ 2 = (B-a)/4*(1/(z+a)-1/(z+B)) := by
    rw [sinh_eq,div_pow,sub_sq,he',he, mul_assoc (2:ℝ),he'']
    field_simp
    ring
  refine le_trans (pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2) ?_
  rw [hs]
  have hp : a≤B := le_min hab (le_of_not_ge ht')
  have hq : B≤b := min_le_left _ _
  exact mul_le_mul (by linarith) (sub_le_sub_left
    (one_div_le_one_div_of_le (by positivity) (by linarith)) _)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))) (by linarith)

private theorem exp_upper {x : ℝ} (hx : 0≤x) : exp (-x) ≤ 1-x+x^2/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
  nlinarith [mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) h,
    sq_nonneg (x^2)]

def stepMean (μ : Measure ℝ) (z a b : ℝ) := ∫ T, exp (-(actionChange z a b T)) ∂μ

def cum (μ : Measure ℝ) (z b : ℝ) := (∫ T,capLog z b T ∂μ)/2

theorem step_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T)
    {z a b : ℝ} (hz : 0<z) (ha : 0≤a) (hab : a≤b) :
    0<stepMean μ z a b ∧ log (stepMean μ z a b)+(cum μ z b-cum μ z a)
      ∈ Icc 0 ((b-a)/8*(1/(z+a)-1/(z+b))) := by
  let f := actionChange z a b
  have i1 := cap_integrable μ hp hz ha
  have i2 := cap_integrable μ hp hz (ha.trans hab)
  have hi : Integrable f μ := (i2.sub i1).div_const _
  have hq : Integrable (fun T => exp (-(f T))) μ := by
    apply (integrable_const (1:ℝ)).mono' (continuous_exp.comp_aestronglyMeasurable hi.aestronglyMeasurable.neg)
    filter_upwards [hp] with T hT
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (step_sq hz ha hab hT).1)
  have hj : exp (-(∫ T,f T ∂μ)) ≤ stepMean μ z a b := by
    rw [←integral_neg]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (.of_forall (fun _ => trivial)) hi.neg hq
  have hpos := lt_of_lt_of_le (exp_pos _) hj
  have hE : cum μ z b - cum μ z a = ∫ T,f T ∂μ := by
    unfold cum f actionChange; rw [integral_div,integral_sub i2 i1,sub_div]
  rw [hE]
  refine ⟨hpos,by linarith [(le_log_iff_exp_le hpos).mpr hj],?_⟩
  let c := (b-a)/8*(1/(z+a)-1/(z+b))
  have he : stepMean μ z a b ≤ ∫ T, (1-f T)+c ∂μ := by
    apply integral_mono_ae hq (((integrable_const _).sub hi).add (integrable_const _))
    filter_upwards [hp] with T hT
    change exp (-(actionChange z a b T)) ≤ 1-actionChange z a b T+c
    obtain ⟨p,q⟩ := step_sq hz ha hab hT
    dsimp [c]
    linarith [exp_upper p]
  rw [integral_add (show Integrable (fun T => 1-f T) μ from (integrable_const _).sub hi)
    (integrable_const _),integral_sub (integrable_const _) hi] at he
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at he
  dsimp [c] at he
  linarith [log_le_sub_one_of_pos hpos]

def phi (μ : Measure ℝ) (z : ℝ) :=
  (∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*ENNReal.ofReal (1/(z+v))).toReal / 2

private theorem phi_split (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T)
    {z R a : ℝ} (hz : 0<z) (hr : 0<R) (ha : a≤R)
    (surv : ∀ v, a<v → μ (Ioi v)=ENNReal.ofReal (a^2/v^2)) :
    phi μ z - cum μ z R ∈ Icc 0 (a^2/(4*R^2)) := by
  let ν := μ.map (min R)
  have mm : Measurable (min R) := measurable_const.min measurable_id
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mm.aemeasurable
  have hu : ∀ᵐ T ∂ν,0≤T := by
    apply (ae_map_iff mm.aemeasurable measurableSet_Ici).mpr
    exact hp.mono fun _ h => le_min hr.le h
  let f := fun v : ℝ => ENNReal.ofReal (1/(z+v))
  have split : (∫⁻ v in Ioi (0:ℝ), μ (Ioi v)*f v) =
      (∫⁻ v in Ioi (0:ℝ), ν (Ioi v)*f v)+(∫⁻ v in Ioi R,μ (Ioi v)*f v) := by
    rw [←Ioc_union_Ioi_eq_Ioi hr.le,lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have small : (∫⁻ v in Ioc 0 R,μ (Ioi v)*f v) = ∫⁻ v in Ioc 0 R,ν (Ioi v)*f v := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro v hv
      change _=μ.map (min R) (Ioi v)*f v
      have hs : (min R) ⁻¹' Ioi v = Ioi v := by ext T; simp [hv.2]
      rw [Measure.map_apply mm measurableSet_Ioi,hs]
    have large : (∫⁻ v in Ioi R, ν (Ioi v)*f v)=0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hs : (min R) ⁻¹' Ioi v = ∅ := by ext T; simp [not_lt.mpr (le_of_lt (show R<v from hv))]
      simp [ν,Measure.map_apply mm measurableSet_Ioi,hs]
    rw [small,large,add_zero]
  have rest : (∫⁻ v in Ioi R,μ (Ioi v)*f v) ≤ ENNReal.ofReal (a^2/(2*R^2)) := by
    trans ∫⁻ v in Ioi R, ENNReal.ofReal (a^2*v^(-3:ℝ))
    · apply setLIntegral_mono' measurableSet_Ioi
      intro v hv
      have hv' : 0<v := hr.trans hv
      rw [surv v (ha.trans_lt hv),←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_neg hv'.le,show v^(3:ℝ) = v^3 by norm_cast]
      trans a^2/v^2*(1/v)
      · exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hv' (by linarith))
          (by positivity)
      field_simp
      exact le_rfl
    have h := (integrableOn_Ioi_rpow_of_lt (a:=(-3:ℝ)) (by norm_num) hr).const_mul (a^2)
    rw [←ofReal_integral_eq_lintegral_ofReal h,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hr]
    · norm_num
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by field_simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact mul_nonneg (sq_nonneg _) (rpow_nonneg (hr.trans hv).le _)
  have first : (∫⁻ v in Ioi (0:ℝ), ν (Ioi v)*f v) =
      ENNReal.ofReal (∫ T,capLog z R T ∂μ) := by
    rw [(stopping_law ν hu hz one_pos).1,lintegral_map (by fun_prop) mm,
      ofReal_integral_eq_lintegral_ofReal (cap_integrable μ hp hz hr.le)]
    · rfl
    filter_upwards [hp] with T ht
    exact log_nonneg (le_add_of_nonneg_right (div_nonneg (le_min hr.le ht) hz.le))
  have hr' : (∫⁻ v in Ioi R,μ (Ioi v)*f v) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top rest
  have hc : 0≤∫ T,capLog z R T ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hp] with T ht
    exact log_nonneg (le_add_of_nonneg_right (div_nonneg (le_min hr.le ht) hz.le))
  unfold phi cum
  rw [split,first,ENNReal.toReal_add ENNReal.ofReal_ne_top hr',ENNReal.toReal_ofReal hc]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top rest
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  constructor
  · linarith [ENNReal.toReal_nonneg (a:=∫⁻ v in Ioi R,μ (Ioi v)*f v)]
  rw [show a^2/(4*R^2) = a^2/(2*R^2)/2 by ring]
  linarith

/-- Uniform exit-transfer error at every spectral value above the gap.
Only the specified upper tail of the exit law enters the estimate. -/
theorem exit_error (μ : Measure ℝ) [IsProbabilityMeasure μ] (hp : ∀ᵐ T ∂μ,0≤T)
    {z h a mesh : ℝ} (hh : 0<h) (hz : h≤z) (ha : 0<a) (hd : 0≤mesh)
    (surv : ∀ v, a<v → μ (Ioi v)=ENNReal.ofReal (a^2/v^2))
    (r : ℕ → ℝ) (n : ℕ) (r0 : r 0=0) (rm : Monotone r)
    (width : ∀ i<n, r (i+1)-r i≤mesh) (stop : a≤r n) :
    log (∏ i ∈ Finset.range n, stepMean μ z (r i) (r (i+1))) + phi μ z ∈
      Icc 0 (mesh/(8*h)+a^2/(4*r n^2)) := by
  have hZ := hh.trans_le hz
  have lo (i) : 0≤r i := r0 ▸ rm (Nat.zero_le i)
  have step (i) := step_bound μ hp hZ (lo i) (rm (Nat.le_succ i))
  let F := fun i => log (stepMean μ z (r i) (r (i+1))) +
    (cum μ z (r (i+1))-cum μ z (r i))
  have h0 : cum μ z (r 0)=0 := by
    rw [cum,r0,show (∫ T,capLog z 0 T ∂μ) = ∫ _ : ℝ,(0:ℝ) ∂μ by
      apply integral_congr_ae
      filter_upwards [hp] with T hT
      simp [capLog,min_eq_left hT]]
    simp
  have eq : ∑ i ∈ Finset.range n,F i =
      log (∏ i ∈ Finset.range n, stepMean μ z (r i) (r (i+1))) + cum μ z (r n) := by
    unfold F
    rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => cum μ z (r i)),h0,
      sub_zero,Real.log_prod _ _ (fun i _ => (step i).1.ne')]
  have lb : 0≤∑ i ∈ Finset.range n,F i := Finset.sum_nonneg fun i _ => (step i).2.1
  have ub : ∑ i ∈ Finset.range n,F i ≤ mesh/(8*h) := by
    trans ∑ i ∈ Finset.range n,mesh/8*(1/(z+r i)-1/(z+r (i+1)))
    · refine Finset.sum_le_sum fun i hi => (step i).2.2.trans ?_
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (width i (Finset.mem_range.mp hi)) (by norm_num)) (sub_nonneg.mpr
          (one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hZ (lo i))
            (add_le_add_left (rm (Nat.le_succ i)) _)))
    rw [←Finset.mul_sum, Finset.sum_range_sub' (fun i => 1/(z+r i)),r0,add_zero]
    rw [show mesh/(8*h)=mesh/8*(1/h) by ring]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _
      (one_div_nonneg.mpr (add_nonneg hZ.le (lo n)))).trans
        (one_div_le_one_div_of_le hh hz)) (by positivity)
  rw [eq] at lb ub
  obtain ⟨l,u⟩ := phi_split μ hp hZ (ha.trans_le stop) stop surv
  constructor <;> linarith

end UV.LocalLaws
