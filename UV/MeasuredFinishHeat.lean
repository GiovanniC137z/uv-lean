import UV.MeasuredFinishHard
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Full proper-time response after a subtraction at zero. This
choice works both for the unweighted Dirac trace and the joint heat
source. All alternating moments below are ordinary real derivatives. -/
noncomputable section
namespace UV.MeasuredFinish
open MeasureTheory Set Real Filter Metric
open scoped Topology

abbrev parameterLaw := (volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))
theorem parameter_support : ∀ᵐ u ∂parameterLaw, u.1 ∈ Ioc (0:ℝ) 1 ∧ 0<u.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
  (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))

def heatSub (W : ℝ→ℝ) (s X : ℝ) (u : ℝ×ℝ) :=
  betaParameter u.1 * W u.2 / u.2 *
    (exp (-(s+betaParameter u.1*X)*u.2) - exp (-s*u.2))

def heatJet (W : ℝ→ℝ) (s : ℝ) (n : ℕ) (X : ℝ) (u : ℝ×ℝ) :=
  (-betaParameter u.1)^(n+1)*betaParameter u.1*W u.2*
    (u.2^n * exp (-(s+betaParameter u.1*X)*u.2))

def response (W : ℝ→ℝ) (s e X : ℝ) := e^2/(2*π^2) * (∫ u, heatSub W s X u ∂parameterLaw)

structure HeatAdmissible (W : ℝ→ℝ) : Prop where
  meas : Measurable W
  bound : ∀ t, 0<t → W t ∈ Icc (0:ℝ) 1

def jetBudget (s : ℝ) (n : ℕ) (u : ℝ×ℝ) := u.2^n*exp (-(s/2)*u.2)

variable {s X e a : ℝ} {n p : ℕ} {W : ℝ→ℝ}

theorem budget_integrable (hs : 0<s) (n : ℕ) : Integrable (jetBudget s n) parameterLaw := by
  simpa only [one_mul] using
    (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) (1:ℝ)).mul_prod
      (exponential_natural_moment_integrable n (half_pos hs))

private theorem heat_exp_le {b t : ℝ} (hs : 0<s) (hb : b ∈ Icc (0:ℝ) 1)
    (hX : -(s/2)<X) (ht : 0<t) : exp (-(s+b*X)*t) ≤ exp (-(s/2)*t) := by
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg hb.1 (sub_pos.mpr hX).le,
      mul_nonneg hs.le (sub_nonneg.mpr hb.2)]) ht.le

theorem jet_bound (hw : HeatAdmissible W) (hs : 0<s) (hX : -(s/2)<X)
    (n : ℕ) (u : ℝ×ℝ) (h : u.1 ∈ Ioc (0:ℝ) 1 ∧ 0<u.2) :
    ‖heatJet W s n X u‖ ≤ jetBudget s n u := by
  obtain ⟨hb,ht⟩ := And.intro (beta_bounds h.1) h.2
  obtain ⟨hw0,hw1⟩ := hw.bound _ ht
  have hp : 0≤betaParameter u.1 := hb.1
  simp only [heatJet,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg hp,
    abs_of_nonneg hw0,abs_of_pos ht,abs_of_pos (exp_pos _)]
  refine le_trans (mul_le_of_le_one_left (by positivity) ?_) ?_
  · exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ hp hb.2) hp hb.2) hw0 hw1
  · exact mul_le_mul_of_nonneg_left (heat_exp_le hs hb hX ht) (by positivity)

theorem sub_bound (hw : HeatAdmissible W) (hs : 0<s) (hX : -(s/2)<X)
    (u : ℝ×ℝ) (h : u.1 ∈ Ioc (0:ℝ) 1 ∧ 0<u.2) :
    ‖heatSub W s X u‖ ≤ |X| * jetBudget s 0 u := by
  have hb := beta_bounds h.1
  have hp := hb.1
  have ht := h.2
  have hw' := hw.bound _ ht
  have hw0 := hw'.1
  let y := -(s+betaParameter u.1*X)*u.2
  let z := -s*u.2
  have he : |exp y - exp z| ≤ exp (-(s/2)*u.2)*(u.2*|X|) := by
    have diff : |y-z|≤u.2*|X| := by
      rw [show y-z= -(betaParameter u.1*(u.2*X)) by dsimp [y,z]; ring,abs_neg,abs_mul,
        abs_of_nonneg hp,abs_mul,abs_of_pos ht]
      exact mul_le_of_le_one_left (by positivity) hb.2
    have aux (v w : ℝ) (hv : exp v≤exp (-(s/2)*u.2)) (hd : |v-w|≤u.2*|X|) :
        exp v-exp w ≤ exp (-(s/2)*u.2)*(u.2*|X|) := by
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (w-v)) (exp_pos v).le
      rw [←exp_add,sub_add_cancel] at h
      exact (show exp v-exp w≤exp v*(u.2*|X|) by
        nlinarith [mul_le_mul_of_nonneg_right ((le_abs_self _).trans hd) (exp_pos v).le]).trans
        (mul_le_mul_of_nonneg_right hv (by positivity))
    exact abs_sub_le_iff.mpr ⟨aux y z (heat_exp_le hs hb hX ht) diff,
      aux z y (exp_le_exp.mpr (by unfold z; nlinarith)) (by rwa [abs_sub_comm])⟩
  rw [heatSub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :
    0≤betaParameter u.1*W u.2/u.2)]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤betaParameter u.1*W u.2/u.2)).trans
  calc
    _ = betaParameter u.1*W u.2*(|X| *jetBudget s 0 u) := by unfold jetBudget; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by unfold jetBudget; positivity) (mul_le_one₀ hb.2 hw0 hw'.2)

theorem sub_integrable (hw : HeatAdmissible W) (hs : 0<s) (hX : -(s/2)<X) :
    Integrable (heatSub W s X) parameterLaw := by
  have := hw.meas
  exact ((budget_integrable hs 0).const_mul |X|).mono'
    (by unfold heatSub betaParameter; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    (parameter_support.mono (sub_bound hw hs hX))

theorem jet_integrable (hw : HeatAdmissible W) (hs : 0<s) (hX : -(s/2)<X) (n : ℕ) :
    Integrable (heatJet W s n X) parameterLaw := by
  have := hw.meas
  exact (budget_integrable hs n).mono'
    (by unfold heatJet betaParameter; exact (by fun_prop : Measurable _).aestronglyMeasurable)
    (parameter_support.mono (jet_bound hw hs hX n))

def parameterJet (W : ℝ→ℝ) (s : ℝ) : ℕ→ℝ→ℝ×ℝ→ℝ
  | 0 => heatSub W s
  | n+1 => heatJet W s n

theorem parameter_integrable (hw : HeatAdmissible W) (hs : 0<s) (hX : -(s/2)<X) (n : ℕ) :
    Integrable (parameterJet W s n X) parameterLaw := by
  cases n
  · exact sub_integrable hw hs hX
  · exact jet_integrable hw hs hX _

theorem jet_deriv (W : ℝ→ℝ) (s X : ℝ) (n : ℕ) (u : ℝ×ℝ) (ht : 0<u.2) :
    HasDerivAt (fun Y => parameterJet W s n Y u) (heatJet W s n X u) X := by
  have hd := (((((hasDerivAt_id' X).const_mul (betaParameter u.1)).const_add s).neg).mul_const u.2).exp
  cases n with
  | zero =>
    convert (hd.sub_const (exp (-s*u.2))).const_mul
      (betaParameter u.1*W u.2/u.2) using 1
    simp only [heatJet,Pi.neg_apply]; field_simp; ring
  | succ n =>
    convert (hd.const_mul (u.2^n)).const_mul
      ((-betaParameter u.1)^(n+1)*betaParameter u.1*W u.2) using 1
    simp only [heatJet,Pi.neg_apply]; ring

theorem response_jet (hw : HeatAdmissible W) (hs : 0<s) (e : ℝ)
    (n : ℕ) (hX : -(s/2)<X) :
    iteratedDeriv n (response W s e) X =
      e^2/(2*π^2) * ∫ u, parameterJet W s n X u ∂parameterLaw := by
  induction n generalizing X with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have h : ∀ y ∈ ball X (X- -(s/2)), -(s/2)<y := by
      intro y hy
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
      linarith
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=parameterJet W s n) (F':=heatJet W s n) (bound:=jetBudget s n) (x₀:=X)
      (sub_pos.mpr hX)
      ((eventually_gt_nhds hX).mono fun _ hy => (parameter_integrable hw hs hy n).aestronglyMeasurable)
      (parameter_integrable hw hs hX n) (jet_integrable hw hs hX n).aestronglyMeasurable
      (parameter_support.mono fun u hu y hy => jet_bound hw hs (h y hy) n u hu)
      (budget_integrable hs n)
      (parameter_support.mono fun u hu y _ => jet_deriv W s y n u hu.2)).2
    rw [iteratedDeriv_succ]
    exact ((hd.const_mul (e^2/(2*π^2))).congr_of_eventuallyEq
      ((eventually_gt_nhds hX).mono fun _ hy => ih hy)).deriv


theorem unit_admissible : HeatAdmissible (fun _ => 1) :=
  ⟨measurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩

theorem record_admissible (ha : 0<a) (hp : 0<p) : HeatAdmissible (heatWeight a p) := by
  refine ⟨by unfold heatWeight; fun_prop,fun _ ht => ?_⟩
  exact ⟨(heat_weight_bounds ha hp ht).1,(heat_weight_bounds ha hp ht).2.1⟩

theorem residual_restrict (ha : 0<a) (p : ℕ) (f : ℝ→ℝ) :
    (∫ t in Ioi (0:ℝ), (1-heatWeight a p t)*f t) =
      ∫ t in Ioc 0 a, (1-(t/a)^p)*f t := by
  have eq : (fun t => (1-heatWeight a p t)*f t) =ᵐ[volume.restrict (Ioi 0)]
      (Iic a).indicator (fun t => (1-(t/a)^p)*f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    simp only [Set.indicator,mem_Iic,heatWeight]
    split
    next h => rw [min_eq_left (pow_le_one₀ (by positivity) ((div_le_one ha).mpr h))]
    next h => rw [min_eq_right (one_le_pow₀ ((one_le_div ha).mpr (not_le.mp h).le)),
      sub_self,zero_mul]
  rw [integral_congr_ae eq,integral_indicator measurableSet_Iic,Measure.restrict_restrict
    measurableSet_Iic,inter_comm,Ioi_inter_Iic]

theorem heat_complement (ha : 0<a) (hp : 0<p) (hs : 0<s)
    (e : ℝ) (hX : -(s/2)<X) :
    response (fun _ => 1) s e X - response (heatWeight a p) s e X =
      e^2/(2*π^2) * ∫ x in Ioc (0:ℝ) 1, betaParameter x *
        ∫ t in Ioc 0 a, (1-(t/a)^p)*exp (-(s*t))*(exp (-(betaParameter x*t*X))-1)/t := by
  have hu := sub_integrable unit_admissible hs hX
  have hw := sub_integrable (record_admissible ha hp) hs hX
  rw [response,response,←mul_sub,←integral_sub hu hw]
  congr 1
  rw [integral_prod (fun u => heatSub (fun _ => 1) s X u - heatSub (heatWeight a p) s X u) (hu.sub hw)]
  apply integral_congr_ae
  filter_upwards with x
  let f := fun t => betaParameter x*exp (-(s*t))*(exp (-(betaParameter x*t*X))-1)/t
  calc
    _ = ∫ t in Ioi (0:ℝ), (1-heatWeight a p t)*f t := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [heatSub,f]
      rw [show -(s+betaParameter x*X)*t=-(s*t)+ -(betaParameter x*t*X) by ring,
        exp_add,neg_mul]
      ring
    _ = _ := by
      rw [residual_restrict ha p f,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      unfold f; ring

def alternating (W : ℝ→ℝ) (s e : ℝ) (k : ℕ) :=
  (-1:ℝ)^k * iteratedDeriv k (response W s e) 0

def momentCost (s a : ℝ) (p n : ℕ) :=
  (∫ x in Ioc (0:ℝ) 1, betaParameter x^(n+2)) *
    ∫ t in Ioc 0 a, (1-(t/a)^p)*(t^n*exp (-(s*t)))

theorem heat_moment_difference (ha : 0<a) (hp : 0<p) (hs : 0<s)
    (e : ℝ) (n : ℕ) :
    alternating (fun _ => 1) s e (n+1) - alternating (heatWeight a p) s e (n+1) =
      e^2/(2*π^2) * momentCost s a p n := by
  have hx : -(s/2)<0 := by linarith
  have hw := record_admissible ha hp
  have hu := jet_integrable unit_admissible hs hx n
  have hi := jet_integrable hw hs hx n
  rw [alternating,alternating,response_jet unit_admissible hs e _ hx,response_jet hw hs e _ hx,
    parameterJet,parameterJet,←mul_sub,←mul_sub,←integral_sub hu hi,
    mul_left_comm,←integral_const_mul]
  congr 1
  rw [momentCost,←residual_restrict ha p (fun t => t^n * exp (-(s*t))),←integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [heatJet,mul_zero,add_zero,neg_mul]
  rw [mul_sub]
  simp only [←mul_assoc,←mul_pow,neg_mul_neg,one_mul]
  ring

private theorem positive_interval {b : ℝ} (hb : 0<b) {f : ℝ→ℝ} (hc : Continuous f)
    (hp : ∀ x ∈ Ioo 0 b, 0<f x) : 0 < ∫ x in Ioc 0 b, f x := by
  rw [integral_Ioc_eq_integral_Ioo]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => (hp x hx).le)
    (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mpr
  have he : Ioo 0 b ⊆ Function.support f := fun x hx => (hp x hx).ne'
  rw [inter_eq_self_of_subset_right he]
  exact isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)

theorem heat_moment_positive (ha : 0<a) (hp : 0<p) (hs : 0<s)
    (he : e≠0) (n : ℕ) :
    0 < alternating (fun _ => 1) s e (n+1) - alternating (heatWeight a p) s e (n+1) := by
  rw [heat_moment_difference ha hp hs,momentCost]
  refine mul_pos (by positivity) (mul_pos ?_ ?_)
  · apply positive_interval zero_lt_one (by unfold betaParameter; fun_prop)
    intro x hx
    exact pow_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _
  · apply positive_interval ha (by fun_prop)
    intro t ht
    have ht' := ht.1
    have hx : (t/a)^p<1 := pow_lt_one₀ (by positivity) ((div_lt_one ha).mpr ht.2) hp.ne'
    exact mul_pos (sub_pos.mpr hx) (by positivity)

def recordResponse (s e a : ℝ) (p : ℕ) (X : ℝ) :=
  e^2/(2*π^2) * ∫ x in Ioc (0:ℝ) 1, betaParameter x *
    ∫ t in Ioi (0:ℝ), heatWeight a p t * exp (-(t*(s+betaParameter x*X)))/t

private def recordKernel (s a : ℝ) (p : ℕ) (X : ℝ) (u : ℝ×ℝ) :=
  betaParameter u.1*(heatWeight a p u.2 * exp (-(u.2*(s+betaParameter u.1*X)))/u.2)

private theorem recordInt (ha : 0<a) (hp : 0<p) (hs : 0<s) (hX : -(s/2)<X) :
    Integrable (recordKernel s a p X) parameterLaw := by
  refine ((budget_integrable hs 0).div_const a).mono'
    (by unfold recordKernel betaParameter heatWeight; exact
      (by fun_prop : Measurable _).aestronglyMeasurable) ?_
  filter_upwards [parameter_support] with u hu
  have ht := hu.2
  have hb := beta_bounds hu.1
  have hp' := hb.1
  have hw := heat_weight_bounds ha hp ht
  have hw' := hw.1
  have he := heat_exp_le hs hb hX ht
  unfold recordKernel jetBudget
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_zero,one_mul,
    mul_comm u.2 (s+_),←neg_mul]
  apply (mul_le_of_le_one_left (by positivity) hb.2).trans
  calc
    _ ≤ (u.2/a)*exp (-(s/2)*u.2)/u.2 :=
      div_le_div_of_nonneg_right (mul_le_mul hw.2.2 he (by positivity) (by positivity)) ht.le
    _ = _ := by field_simp

theorem record_subtraction (ha : 0<a) (hp : 0<p) (hs : 0<s) (e : ℝ) (hX : -(s/2)<X) :
    recordResponse s e a p X - recordResponse s e a p 0 = response (heatWeight a p) s e X := by
  have eq (Y : ℝ) (hY : -(s/2)<Y) :
      recordResponse s e a p Y = e^2/(2*π^2) * ∫ u, recordKernel s a p Y u ∂parameterLaw := by
    rw [recordResponse,integral_prod _ (recordInt ha hp hs hY)]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [←integral_const_mul]
    rfl
  have hx : -(s/2)<0 := by linarith
  rw [eq X hX,eq 0 hx,response,←mul_sub,←integral_sub (recordInt ha hp hs hX) (recordInt ha hp hs hx)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  unfold recordKernel heatSub
  ring

theorem record_moments (ha : 0<a) (hp : 0<p) (hs : 0<s) (e : ℝ) (n : ℕ) :
    alternating (fun _ => 1) s e (n+1) -
      (-1:ℝ)^(n+1) * iteratedDeriv (n+1) (recordResponse s e a p) 0 =
      e^2/(2*π^2)*momentCost s a p n := by
  have hh : deriv (recordResponse s e a p) =ᶠ[𝓝 0] deriv (response (heatWeight a p) s e) := by
    have hx : -(s/2)<0 := by linarith
    filter_upwards [eventually_gt_nhds hx] with y hy
    have h : (fun X => recordResponse s e a p X - recordResponse s e a p 0) =ᶠ[𝓝 y]
        response (heatWeight a p) s e :=
      (eventually_gt_nhds hy).mono (fun _ ht => record_subtraction ha hp hs e ht)
    simpa using h.deriv_eq
  rw [iteratedDeriv_succ',hh.iteratedDeriv_eq]
  simpa only [alternating,iteratedDeriv_succ'] using heat_moment_difference ha hp hs e n

end UV.MeasuredFinish
