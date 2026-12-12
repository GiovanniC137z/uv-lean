import UV.SpinGapEnergy

/-! Positivity and domination for singular Friedrichs heat.

The only inputs for the larger potential are the variational definition
of its resolvents and the strong Euler definition of heat. The comparison
operator comes from the explicit Green construction. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open UV.RadialHeatOrder

theorem charged_barrier {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    {V : ℝ → ℝ} (hm : ∀ r ∈ Ioo (0:ℝ) 1, potential (3*c) r ≤ V r)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hp : ∀ r, 0 ≤ f r) :
    ∃ v d, Barrier V f t v d ∧ ∀ᵐ r ∂radialMeasure,
      realRadialResolvent hc b e he t (regularRadial f hf.continuous) r = v r := by
  obtain ⟨u,d,hu,_,_,hr,hODE⟩ :=
    charged_resolvent_continuous_ode hc b e he ht f hf.continuous
  have hp' : ∀ᵐ r ∂radialMeasure, 0 ≤ u r := by
    filter_upwards [realRadialResolvent_continuous_nonnegative hc b e he ht f hf.continuous hp,
      hr] with r hx heq
    rwa [heq] at hx
  have hpos := UV.ExpandedPositiveRadialKernel.continuous_nonnegative_of_ae _ hu hp'
  have hD (n : ℕ) : ContDiffOn ℝ n u (Ioo 0 1) ∧ ContDiffOn ℝ n d (Ioo 0 1) := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr hu.continuousOn,
        contDiffOn_zero.mpr fun x hx => (hODE x hx).2.continuousAt.continuousWithinAt⟩
    | succ n ih =>
      have hV : ContDiffOn ℝ n (potential (3*c)) (Ioo 0 1) := by
        unfold potential
        exact (contDiffOn_const.div (contDiffOn_id.pow _) (fun r hr => pow_ne_zero _ hr.1.ne')).add
          (contDiffOn_const.div (contDiffOn_id.pow _) (fun r hr => pow_ne_zero _ hr.1.ne'))
      constructor
      · rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun x hx => (hODE x hx).1.differentiableAt.differentiableWithinAt,by simp,?_⟩
        exact ih.2.congr (fun x hx => (hODE x hx).1.deriv)
      · rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun x hx => (hODE x hx).2.differentiableAt.differentiableWithinAt,by simp,?_⟩
        exact (((hV.add contDiffOn_const).mul ih.1).sub
          (contDiffOn_const.mul ((contDiff_infty.mp hf n).contDiffOn))).congr
          (fun x hx => (hODE x hx).2.deriv)
  let v := fun r => max (u r) 0
  have hEq : EqOn v u (Ioo 0 1) := fun r hx => max_eq_left (hpos r ⟨hx.1,hx.2.le⟩)
  refine ⟨v,d,⟨fun r => le_max_right _ _, (contDiffOn_infty.mpr fun n => (hD n).1).congr hEq,
    contDiffOn_infty.mpr fun n => (hD n).2,?_,?_⟩,?_⟩
  · intro r hx
    apply (hODE r hx).1.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with x h
    exact hEq h
  · intro r hx
    rw [(hODE r hx).2.deriv,hEq hx]
    calc
      _ = (1+t*potential (3*c) r)*u r-f r := by field_simp; ring
      _ ≤ _ := by gcongr; exact hpos _ ⟨hx.1,hx.2.le⟩; exact hm _ hx
  · filter_upwards [hr,hp'] with r h1 h2
    exact h1.trans (max_eq_left h2).symm

theorem resolvent_domination {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Ioo 0 1))
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, potential (3*c) r ≤ V r)
    {R : RealRadialL2 →L[ℝ] RealRadialL2} (hR : FriedrichsResolvent V t R) :
    (∀ f, nonnegativeRadial f → nonnegativeRadial (R f)) ∧
    ∀ f, nonnegativeRadial f → nonnegativeRadial (realRadialResolvent hc b e he t f - R f) := by
  have hn : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ V r :=
    fun r hr => (charged_potential_nonnegative _ _).trans (hm r hr)
  constructor
  · apply smooth_positive_dense
    intro f hf hp
    have hb : Barrier V (-f) t (fun _ => 0) (fun _ => 0) := by
      refine ⟨fun _ => le_rfl,contDiffOn_const,contDiffOn_const,fun _ _ => hasDerivAt_const _ _,?_⟩
      intro r _
      simpa using hp r
    have hh := resolvent_le_barrier ht hV hn hf.continuous.neg hb hR
    let F := regularRadial f hf.continuous
    have heq : regularRadial (-f) hf.continuous.neg = -F := by
      apply Lp.ext
      filter_upwards [regularRadial_coe (-f) hf.continuous.neg,
        regularRadial_coe f hf.continuous,Lp.coeFn_neg F] with r hx hy hz
      rw [hx,hz,Pi.neg_apply,Pi.neg_apply]
      exact congrArg Neg.neg hy.symm
    erw [heq,map_neg] at hh
    filter_upwards [hh,Lp.coeFn_neg (R F)] with r hx hy
    rw [hy,Pi.neg_apply] at hx
    exact neg_nonpos.mp hx
  · apply smooth_positive_dense (realRadialResolvent hc b e he t - R)
    intro f hf hp
    obtain ⟨v,d,hb,hr⟩ := charged_barrier hc b e he ht hm f hf hp
    let F := regularRadial f hf.continuous
    filter_upwards [hr,resolvent_le_barrier ht hV hn hf.continuous hb hR,
      Lp.coeFn_sub (realRadialResolvent hc b e he t F) (R F)] with r h₁ h₂ h₃
    change 0 ≤ (realRadialResolvent hc b e he t F - R F) r
    rw [h₃,Pi.sub_apply]
    exact sub_nonneg.mpr (h₂.trans_eq h₁.symm)

def FriedrichsHeat (V : ℝ → ℝ) (H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2) : Prop :=
  ∃ R : ℝ → RealRadialL2 →L[ℝ] RealRadialL2,
    (∀ t, 0 < t → FriedrichsResolvent V t (R t)) ∧
    ∀ t, 0 < t → ∀ f : RealRadialL2, Tendsto (fun n : ℕ => (R (t/n))^[n] f)
      atTop (𝓝 (H t f))

theorem heat_domination {ι : Type*} {c t : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) (ht : 0 < t)
    {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Ioo 0 1))
    (hm : ∀ r ∈ Ioo (0:ℝ) 1, potential (3*c) r ≤ V r)
    {H : ℝ → RealRadialL2 →L[ℝ] RealRadialL2} (hH : FriedrichsHeat V H)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (H t f) ∧ nonnegativeRadial (realRadialHeat hc b e he t f - H t f) := by
  obtain ⟨R,hR,hlim⟩ := hH
  constructor
  · apply nonnegativeRadial_isClosed.mem_of_tendsto (hlim t ht f)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hs : 0 < t/n := by positivity
    exact positive_operator_iterate_nonnegative _
      (resolvent_domination hc b e he hs hV hm (hR _ hs)).1 n f hf
  · apply nonnegativeRadial_isClosed.mem_of_tendsto
      ((realRadialHeat_euler_limit hc b e he ht.le f).sub (hlim t ht f))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hs : 0 < t/n := by positivity
    have h := resolvent_domination hc b e he hs hV hm (hR _ hs)
    exact positive_operator_iterate_order _ _ (realRadialResolvent_nonnegative hc b e he hs)
      h.1 h.2 n f hf

end UV.SpinGap
