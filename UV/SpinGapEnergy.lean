import UV.SpinGapTruncation

/-! Variational comparison against a smooth nonnegative supersolution.

A Friedrichs resolvent is specified in its Dirichlet-principle convention.
It is the L² limit of minimizing sequences on the original smooth core.
The inequality below only uses tests on that core. In particular, no
assertion about singular closed forms being stable under maxima is needed.
-/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap

def cost (V : ℝ → ℝ) (t : ℝ) (f : ℝ → ℝ) (u : radialTests) (r : ℝ) :=
  (u.val r - f r)^2 + t * ((deriv u.val r)^2 + V r * (u.val r)^2)

def action (V : ℝ → ℝ) (t : ℝ) (f : ℝ → ℝ) (u : radialTests) :=
  ∫ r, cost V t f u r ∂radialMeasure

def FriedrichsResolvent (V : ℝ → ℝ) (t : ℝ) (R : RealRadialL2 →L[ℝ] RealRadialL2) : Prop :=
  ∀ (f : ℝ → ℝ) (hf : Continuous f), ∃ u : ℕ → radialTests,
    Tendsto (fun n => radialTestEmbedding (u n)) atTop (𝓝 (R (regularRadial f hf))) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w, action V t f (u n) ≤ action V t f w + ε

theorem cost_integrable {V f : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Ioo 0 1))
    (t : ℝ) (hf : Continuous f) (u : radialTests) : Integrable (cost V t f u) radialMeasure := by
  have h := (cutoff_mul_smooth u.property.1 u.property.2 hV).continuous
  have hu := u.property.1.continuous
  have hC := ((hu.sub hf).pow 2).add
    (continuous_const (y := t) |>.mul (((u.property.1.continuous_deriv (by simp)).pow 2).add
      (h.mul hu)))
  have hC' : Continuous (cost V t f u) := by
    convert hC using 1
    funext x
    unfold cost
    ring
  exact hC'.integrableOn_Icc.mono_set Ioc_subset_Icc_self

structure Barrier (V f : ℝ → ℝ) (t : ℝ) (v d : ℝ → ℝ) : Prop where
  pos : ∀ r, 0 ≤ v r
  smooth : ContDiffOn ℝ ∞ v (Ioo 0 1)
  smooth' : ContDiffOn ℝ ∞ d (Ioo 0 1)
  deriv_eq : ∀ r ∈ Ioo (0:ℝ) 1, HasDerivAt v (d r) r
  super : ∀ r ∈ Ioo (0:ℝ) 1, t * deriv d r ≤ (1 + t*V r)*v r - f r

theorem pointwise_cost_gain {x y g h f t V D : ℝ}
    (ht : 0 < t) (hV : 0 ≤ V)
    (hs : t * D ≤ (1+t*V)*y - f) :
    let w := cut (x-y)
    let k := smoothTransition (x-y)*(g-h)
    (x-w-f)^2 + t*((g-k)^2+V*(x-w)^2) + w^2 + 2*t*(k*h+w*D) ≤
      (x-f)^2 + t*(g^2+V*x^2) := by
  intro w k
  have hw : 0 ≤ w := (cut_bounds _).1
  have hp : 0 ≤ w * (x-w-y) := by
    rcases le_or_gt x y with hxy|hxy
    · simp [w,cut_zero (sub_nonpos.mpr hxy)]
    · exact mul_nonneg hw (by linarith [show w ≤ x-y from cut_le (sub_nonneg.mpr hxy.le)])
  have hD : 0 ≤ k * (2*(g-h)-k) := by
    let a := smoothTransition (x-y)
    have ha : 0 ≤ a := smoothTransition.nonneg _
    have hb : a ≤ 1 := smoothTransition.le_one _
    have eq : k * (2*(g-h)-k) = a*(2-a)*(g-h)^2 := by unfold k a; ring
    rw [eq]
    exact mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
  linarith only [mul_nonneg ht.le hD, hp, mul_nonneg (mul_nonneg ht.le hV) hp,
    mul_nonneg (mul_nonneg ht.le hV) (sq_nonneg w), mul_le_mul_of_nonneg_left hs hw]

set_option maxHeartbeats 700000 in
theorem action_gain {V f v d : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hV : ContDiffOn ℝ ∞ V (Ioo 0 1)) (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ V r)
    (hf : Continuous f) (h : Barrier V f t v d) (u : radialTests) :
    let w : radialTests := ⟨_, cut_test u v h.smooth h.pos⟩
    action V t f (u-w) + ‖radialTestEmbedding w‖^2 ≤ action V t f u := by
  intro w
  let l := fun r => w.val r * d r
  have hl : ContDiff ℝ ∞ l := cutoff_mul_smooth w.property.1 w.property.2 h.smooth'
  have hflat (r : ℝ) (hx : r ∉ Ioo 0 1) : l r = 0 := by
    have hz := image_eq_zero_of_notMem_tsupport (fun ht => hx (w.property.2 ht))
    simp [l,hz]
  have hd := (contDiff_infty_iff_deriv.mp hl).2.continuous
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun r _ => (hl.differentiable (by simp) r).hasDerivAt) (hd.intervalIntegrable ..)
  simp only [intervalIntegral.integral_of_le zero_le_one,hflat 0 (by simp),hflat 1 (by simp),sub_zero] at hi
  change ∫ r, deriv l r ∂radialMeasure = 0 at hi
  have hj : (∫ r, 2*t*deriv l r ∂radialMeasure) = 0 := by rw [integral_const_mul,hi,mul_zero]
  have hn : ‖radialTestEmbedding w‖^2 = ∫ r, w.val r^2 ∂radialMeasure := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [radialTestEmbedding_coe w] with r hr
    simp [hr,pow_two]
  have hw : Integrable (fun r => w.val r^2) radialMeasure :=
    (w.property.1.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hl' : Integrable (fun r => 2*t*deriv l r) radialMeasure :=
    (continuous_const.mul hd).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hu := cost_integrable hV t hf (u-w)
  unfold action
  erw [hn,←integral_add hu hw,←add_zero (∫ r, _ ∂radialMeasure),←hj,←integral_add (hu.add hw) hl']
  apply integral_mono_ae ((hu.add hw).add hl') (cost_integrable hV t hf u)
  rw [radial_measure_eq_open]
  filter_upwards [ae_restrict_mem (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with r hr
  have du := (u.property.1.differentiable (by simp) r).hasDerivAt
  have dw : HasDerivAt w.val (smoothTransition (u.val r-v r)*(deriv u.val r-d r)) r :=
    (cut_deriv _).comp r (du.sub (h.deriv_eq r hr))
  have dd := (h.smooth'.differentiableOn (by simp) r hr).differentiableAt
    (isOpen_Ioo.mem_nhds hr)
  have dl : HasDerivAt l _ r := dw.mul dd.hasDerivAt
  change cost V t f (u-w) r + (w.val r)^2 + 2*t*deriv l r ≤ _
  unfold cost
  rw [dl.deriv,show (u-w).val = u.val-w.val from rfl,Pi.sub_apply,(du.sub dw).deriv]
  exact pointwise_cost_gain ht (hp r hr) (h.super r hr)

theorem resolvent_le_barrier {V f v d : ℝ → ℝ} {t : ℝ}
    {R : RealRadialL2 →L[ℝ] RealRadialL2} (ht : 0 < t)
    (hV : ContDiffOn ℝ ∞ V (Ioo 0 1)) (hp : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ V r)
    (hf : Continuous f) (h : Barrier V f t v d) (hR : FriedrichsResolvent V t R) :
    ∀ᵐ r ∂radialMeasure, R (regularRadial f hf) r ≤ v r := by
  obtain ⟨u,hu,hm⟩ := hR f hf
  let w : ℕ → radialTests := fun n => ⟨_, cut_test (u n) v h.smooth h.pos⟩
  have hw : Tendsto (fun n => radialTestEmbedding (w n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hm (ε^2/2) (by positivity)] with n hn
    rw [dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    have hg : action V t f (u n-w n) + ‖radialTestEmbedding (w n)‖^2 ≤ action V t f (u n) :=
      action_gain ht hV hp hf h (u n)
    linarith [hn (u n-w n),sq_pos_of_pos hε]
  obtain ⟨s,hs,hs'⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨j,hj',hj⟩ := (tendstoInMeasure_of_tendsto_Lp (hw.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have hJ := (ae_all_iff.mpr (fun n => radialTestEmbedding_coe (w n)))
  have hU := (ae_all_iff.mpr (fun n => radialTestEmbedding_coe (u n)))
  filter_upwards [hs',hj,hJ,hU,Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hjr hwr hur hz
  have hcut := cut_smooth.continuous.continuousAt.tendsto.comp (hr.sub_const (v r))
  have he : Tendsto (fun n => radialTestEmbedding (w (s n)) r) atTop
      (𝓝 (cut (R (regularRadial f hf) r - v r))) := by
    apply hcut.congr
    intro n
    simp only [Function.comp_apply,hwr,hur]
    rfl
  by_contra! hb
  have h0 := tendsto_nhds_unique (he.comp hj'.tendsto_atTop) hjr
  rw [hz] at h0
  exact (cut_positive (sub_pos.mpr hb)).ne' h0

end UV.SpinGap
