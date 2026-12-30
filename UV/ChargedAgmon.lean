import UV.ExpandedRadialTipBarrier
import UV.ChargedRadialLowest

/-! Exact Agmon identity for bounded, nonsmooth exponential truncations.
The gradient extends to the endpoints by the charged tip estimate. -/
noncomputable section
open Set Real Filter MeasureTheory UV.ExpandedRadialTipBarrier UV.CollarEigenmode
open scoped NNReal Topology
namespace UV.ChargedBridge.Agmon

structure Mode (j E : ℝ) (u g : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  zero : u 0 = 0
  one : u 1 = 0
  first : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x
  second : ∀ x ∈ Ioo 0 1, HasDerivAt g ((potential j x-E)*u x) x

private def balance (A B C F : ℝ → ℝ) (a b : ℝ) :=
  IntervalIntegrable A volume a b ∧ IntervalIntegrable B volume a b ∧
  IntervalIntegrable C volume a b ∧
  (∫ x in a..b, A x+B x-C x) = F b-F a

private theorem merge {A B C F : ℝ → ℝ} {a b c : ℝ}
    (p : balance A B C F a b) (q : balance A B C F b c) :
    balance A B C F a c := by
  obtain ⟨p1,p2,p3,p4⟩ := p
  obtain ⟨q1,q2,q3,q4⟩ := q
  refine ⟨p1.trans q1,p2.trans q2,p3.trans q3,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((p1.add p2).sub p3) ((q1.add q2).sub q3),p4,q4]
  ring

private def grad (W u : ℝ → ℝ) (x : ℝ) := (deriv (fun y => W y*u y) x)^2
private def pot (j E : ℝ) (W u : ℝ → ℝ) (x : ℝ) := (potential j x-E)*(W x*u x)^2
private def loss (W u : ℝ → ℝ) (x : ℝ) := (deriv W x * u x)^2
private def flux (W u G : ℝ → ℝ) (x : ℝ) := (W x)^2*u x*G x

private theorem piece {j E : ℝ} {u g G : ℝ → ℝ} (h : Mode j E u g)
    (hG : Continuous G) (eG : EqOn g G (Ioo 0 1))
    (ip : IntegrableOn (fun x => (potential j x-E)*u x^2) (Ioc 0 1))
    {W D : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hw : ContinuousOn W (Icc a b)) (hd : ContinuousOn D (Icc a b))
    (hdw : ∀ x ∈ Ioo a b, HasDerivAt W (D x) x) :
    balance (grad W u) (pot j E W u) (loss W u) (flux W u G) a b := by
  have su : Ioo a b ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo ha hb
  have hu := h.cont.mono (Icc_subset_Icc ha hb)
  have ig : IntervalIntegrable (grad W u) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine (((((hd.mul hu).add (hw.mul hG.continuousOn)).pow 2).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)).congr ?_
    filter_upwards [ae_restrict_mem (s:=Ioo a b) measurableSet_Ioo] with x hx
    simp only [grad,((hdw x hx).fun_mul (h.first x (su hx))).deriv,eG (su hx)]
  have il : IntervalIntegrable (loss W u) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine (((hd.mul hu).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem (s:=Ioo a b) measurableSet_Ioo] with x hx
    simp only [loss,(hdw x hx).deriv]
  have ib : IntervalIntegrable (pot j E W u) volume a b := by
    have iw := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (ip.mono_set (Ioc_subset_Ioc ha hb))
    have i := iw.mul_continuousOn (show ContinuousOn (fun x => W x^2) (uIcc a b) by
      rw [uIcc_of_le hab]; exact hw.pow 2)
    convert i using 1
    funext x
    simp only [pot]
    ring
  refine ⟨ig,ib,il,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (((hw.pow 2).mul hu).mul hG.continuousOn) (fun x hx => ?_) ((ig.add ib).sub il)⟩
  have eg : G =ᶠ[𝓝 x] g := (isOpen_Ioo.eventually_mem (su hx)).mono fun _ e => (eG e).symm
  have dg := (h.second x (su hx)).congr_of_eventuallyEq eg
  have du := h.first x (su hx)
  have dw := hdw x hx
  convert (((dw.pow 2).fun_mul du).fun_mul dg) using 1
  simp only [grad,pot,loss,(dw.fun_mul du).deriv,dw.deriv,eg.eq_of_nhds,Pi.pow_apply]
  ring




private theorem endpoint_data {j E : ℝ} {u g : ℝ → ℝ}
    (h : Mode j E u g) (hj : j ≠ 0) :
    (∃ G, Continuous G ∧ EqOn g G (Ioo 0 1)) ∧
    IntegrableOn (fun x => (potential j x-E)*u x^2) (Ioc 0 1) := by
  have hc : 0 < |j|/3 := by positivity
  have e (x : ℝ) : potential (3*(|j|/3)) x = potential j x := by
    rw [show 3*(|j|/3) = |j| by ring]; simp [potential]
  have hg (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (potential (3*(|j|/3)) x*u x - E*u x) x := by
    rw [e,← sub_mul]
    exact h.second x hx
  obtain ⟨_,G,hG,eG⟩ := exists_lipschitz_gradient_extension u g (fun x => E*u x)
    hc h.cont h.zero (continuousOn_const.mul h.cont) h.first hg
  refine ⟨⟨G,hG.continuous,eG⟩,?_⟩
  obtain ⟨M,hM,hb⟩ := exists_bounded_inhomogeneous_second_derivative u g (fun x => E*u x)
    hc h.cont h.zero (continuousOn_const.mul h.cont) h.first hg
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hv : ContinuousOn (potential j) (Ioo 0 1) := by
    unfold potential
    exact (continuousOn_const.div (continuousOn_id.pow _) (fun _ hr => pow_ne_zero _ hr.1.ne')).add
      (continuousOn_const.div (continuousOn_id.pow _) (fun _ hr => pow_ne_zero _ hr.1.ne'))
  refine Integrable.of_bound (((hv.sub continuousOn_const).mul
    ((h.cont.mono Ioo_subset_Icc_self).pow 2)).aestronglyMeasurable measurableSet_Ioo) (M*C) ?_
  filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo] with x hx
  rw [sq,← mul_assoc,norm_mul]
  have he := hb x hx
  rw [e,← sub_mul,← Real.norm_eq_abs] at he
  exact mul_le_mul he (hC _ (Ioo_subset_Icc_self hx)) (norm_nonneg _) hM

/-- Cap r⁻³ at l⁻³ and floor it at h⁻³. -/
def truncation (c l h x : ℝ) :=
  exp (c*(1/(max l (min x h))^3-1/h^3))

theorem cap {l h x c : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hx : 0 < x) (hc : 0 ≤ c) :
    truncation c l h x = min (exp (c*(1/l^3-1/h^3)))
      (exp (c*max (1/x^3-1/h^3) 0)) := by
  have ie {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      1/t^3 ≤ 1/s^3 := one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hs.le hst _)
  unfold truncation
  rcases le_total h x with u|u
  · rw [min_eq_right u,max_eq_right hlh,max_eq_right (sub_nonpos.mpr (ie (hl.trans_le hlh) u)),sub_self]
    exact (min_eq_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_nonneg.mpr (ie hl hlh)) hc))).symm
  rw [min_eq_left u,max_eq_left (sub_nonneg.mpr (ie hx u))]
  rcases le_total x l with d|d
  · rw [max_eq_left d]
    exact (min_eq_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub (ie hx d) le_rfl) hc))).symm
  rw [max_eq_right d]
  exact (min_eq_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub (ie hl d) le_rfl) hc))).symm

private theorem real_balance {j E : ℝ} {u g : ℝ → ℝ}
    (m : Mode j E u g) (hj : j ≠ 0)
    (c : ℝ) {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ 1) :
    let W := truncation c l h
    IntegrableOn (grad W u) (Ioc 0 1) ∧ IntegrableOn (pot j E W u) (Ioc 0 1) ∧
    IntegrableOn (loss W u) (Ioc 0 1) ∧
    (∫ r in Ioc (0:ℝ) 1, (deriv (fun x => W x*u x) r)^2) +
      (∫ r in Ioc (0:ℝ) 1, (potential j r-E)*(W r*u r)^2) =
    (∫ r in Ioc (0:ℝ) 1, (deriv W r*u r)^2) := by
  intro W
  obtain ⟨⟨G,hG,eG⟩,ip⟩ := endpoint_data m hj
  have cw : Continuous W := by
    unfold W truncation
    exact (continuous_const.mul ((continuous_const.div
      ((continuous_const.max (continuous_id.min continuous_const)).pow 3)
      (fun x => pow_ne_zero _ (hl.trans_le (le_max_left _ _)).ne')).sub continuous_const)).rexp
  have pw := @piece j E u g G m hG eG ip W
  have cl := pw (D:=fun _ => 0) le_rfl (hlh.trans hh) hl.le cw.continuousOn
    continuousOn_const (fun x hx => by
      refine (hasDerivAt_const _ (exp (c*(1/l^3-1/h^3)))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hx.2] with y hy
      simp [W,truncation,max_eq_left (le_trans (min_le_left y h) hy.le)])
  have cr := pw (D:=fun _ => 0) (hl.le.trans hlh) le_rfl hh cw.continuousOn
    continuousOn_const (fun x hx => by
      refine (hasDerivAt_const _ 1).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx.1] with y hy
      simp [W,truncation,min_eq_right hy.le,max_eq_right hlh])
  have cm := pw (D:=fun x => W x*(c*(-(3*x^2)/(x^3)^2))) hl.le hh hlh cw.continuousOn
    (cw.continuousOn.mul (continuousOn_const.mul (ContinuousOn.div
      (continuousOn_const.mul (continuousOn_id.pow _)).neg (continuousOn_id.pow _ |>.pow _)
      (fun _ hx => pow_ne_zero _ (pow_ne_zero _ (hl.trans_le hx.1).ne'))))) (fun x hx => by
      have d := (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).pow 3) (pow_ne_zero 3 (hl.trans hx.1).ne')).sub_const
        (1/h^3)).const_mul c
      refine HasDerivAt.congr_of_eventuallyEq ?_ (f:=fun y : ℝ => exp (c*(1/y^3-1/h^3))) ?_
      · simpa [W,truncation,min_eq_left hx.2.le,max_eq_right hx.1.le] using d.exp
      · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        simp only [W,truncation,min_eq_left hy.2.le,max_eq_right hy.1.le])
  obtain ⟨a,b,d,e⟩ := merge (merge cl cm) cr
  rw [intervalIntegral.integral_sub (a.add b) d,intervalIntegral.integral_add a b] at e
  simp only [flux,m.zero,m.one,mul_zero,zero_mul,sub_zero,intervalIntegral.integral_of_le zero_le_one] at e
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at a b d
  exact ⟨a,b,d,sub_eq_zero.mp e⟩

theorem charged_agmon {j E : ℝ} {u g : ℝ → ℝ}
    (m : NormalizedDirichletMode j E u g) (hj : j ≠ 0)
    (c : ℝ) {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ 1) :
    let W := truncation c l h
    (∫ r in Ioc (0:ℝ) 1, (deriv (fun x => W x*u x) r)^2) +
      (∫ r in Ioc (0:ℝ) 1, (potential j r-E)*(W r*u r)^2) =
      (∫ r in Ioc (0:ℝ) 1, (deriv W r*u r)^2) :=
  (real_balance (u:=u) (g:=g) (E:=E) ⟨m.cont,m.zero,m.one,m.first,m.second⟩ hj c hl hlh hh).2.2.2



private theorem diff_cap {l h x : ℝ} (c : ℝ) (hl : 0 < l) (hlh : l ≤ h)
    (hxl : x ≠ l) (hxh : x ≠ h) :
    DifferentiableAt ℝ (truncation c l h) x := by
  rcases hxl.lt_or_gt with e|e
  · apply (differentiableAt_const (exp (c*(1/l^3-1/h^3)))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds e] with y hy
    simp [truncation,max_eq_left (le_trans (min_le_left y h) hy.le)]
  rcases hxh.lt_or_gt with f|f
  · have p : x ≠ 0 := (hl.trans e).ne'
    have d : DifferentiableAt ℝ (fun r : ℝ => exp (c*(1/r^3-1/h^3))) x := by fun_prop (disch:=positivity)
    apply d.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds e f] with y hy
    simp only [truncation,min_eq_left hy.2.le,max_eq_right hy.1.le]
  apply (differentiableAt_const (1:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds f] with y hy
  simp [truncation,min_eq_right hy.le,max_eq_right hlh]

/-- Complex-valued version with no phase, simplicity or normalization restriction.
Each endpoint is handled before integration by parts. -/
theorem charged_agmon_complex {j E : ℝ} {u g : ℝ → ℂ}
    (hu : ContinuousOn u (Icc 0 1)) (zero : u 0 = 0) (one : u 1 = 0)
    (first : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (second : ∀ x ∈ Ioo 0 1, HasDerivAt g (((potential j x-E:ℝ):ℂ)*u x) x)
    (hj : j ≠ 0) (c : ℝ) {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ 1) :
    let W := truncation c l h
    (∫ r in Ioc (0:ℝ) 1, ‖deriv (fun x => (W x:ℂ)*u x) r‖^2) +
      (∫ r in Ioc (0:ℝ) 1, (potential j r-E)*‖(W r:ℂ)*u r‖^2) =
      (∫ r in Ioc (0:ℝ) 1, ‖((deriv W r:ℝ):ℂ)*u r‖^2) := by
  intro W
  have proj (L : ℂ →L[ℝ] ℝ) : Mode j E (L ∘ u) (L ∘ g) := by
    refine ⟨L.continuous.comp_continuousOn hu,by simp [zero],by simp [one],
      fun x hx => L.hasFDerivAt.comp_hasDerivAt x (first x hx),fun x hx => ?_⟩
    have e := L.hasFDerivAt.comp_hasDerivAt x (second x hx)
    rw [← Complex.real_smul,map_smul] at e
    exact e
  obtain ⟨a,b,d,e⟩ := real_balance (proj Complex.reCLM) hj c hl hlh hh
  obtain ⟨a',b',d',e'⟩ := real_balance (proj Complex.imCLM) hj c hl hlh hh
  have ea : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) 1),
      ‖deriv (fun x => (W x:ℂ)*u x) r‖^2 =
      grad W (Complex.reCLM ∘ u) r + grad W (Complex.imCLM ∘ u) r := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem (s:=Ioo (0:ℝ) 1) measurableSet_Ioo,
      ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ l from compl_mem_ae_iff.mpr (measure_singleton l)),ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ h from compl_mem_ae_iff.mpr (measure_singleton h))] with x hx hx1 hx2
    have hw : HasDerivAt W (deriv W x) x := (diff_cap c hl hlh hx1 hx2).hasDerivAt
    have du := first x hx
    unfold grad
    rw [(hw.ofReal_comp.fun_mul du).deriv,(hw.fun_mul (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x du)).deriv,
      (hw.fun_mul (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x du)).deriv]
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pow_two]
  have eb (r : ℝ) : (potential j r-E)*‖(W r:ℂ)*u r‖^2 =
      pot j E W (Complex.reCLM ∘ u) r + pot j E W (Complex.imCLM ∘ u) r := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [pot,pow_two,mul_add]
  have ec (r : ℝ) : ‖((deriv W r:ℝ):ℂ)*u r‖^2 =
      loss W (Complex.reCLM ∘ u) r + loss W (Complex.imCLM ∘ u) r := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [loss,pow_two]
  rw [integral_congr_ae ea,integral_add a a']
  simp_rw [eb,ec]
  rw [integral_add b b',integral_add d d',add_add_add_comm]
  exact congrArg₂ (· + ·) e e'

end UV.ChargedBridge.Agmon
