import UV.CompletionRadialChargedHeatComparison
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Smooth one-sided truncations on the radial form core. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap

def cut (x : ℝ) : ℝ := ∫ s in (0:ℝ)..x, smoothTransition s

theorem cut_deriv (x : ℝ) : HasDerivAt cut (smoothTransition x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (smoothTransition.continuous.intervalIntegrable 0 x)
    smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    smoothTransition.continuous.continuousAt

theorem cut_smooth : ContDiff ℝ ∞ cut := by
  rw [contDiff_infty_iff_deriv, show deriv cut = smoothTransition from
    funext fun x => (cut_deriv x).deriv]
  exact ⟨fun x => (cut_deriv x).differentiableAt, smoothTransition.contDiff⟩

theorem cut_zero {x : ℝ} (hx : x ≤ 0) : cut x = 0 := by
  unfold cut
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
  have h : ∫ s in Ioc x (0:ℝ), smoothTransition s = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun _ hs => smoothTransition.zero_of_nonpos hs.2
  rw [h,neg_zero]

theorem cut_positive {x : ℝ} (hx : 0 < x) : 0 < cut x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (smoothTransition.continuous.intervalIntegrable 0 x)
    (fun _ hs => smoothTransition.pos_of_pos hs.1) hx

theorem cut_le {x : ℝ} (hx : 0 ≤ x) : cut x ≤ x := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hx
    (smoothTransition.continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1:ℝ))) (fun r _ => smoothTransition.le_one r)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using hi

theorem cut_bounds (x : ℝ) : 0 ≤ cut x ∧ max x 0 - 1 ≤ cut x ∧ cut x ≤ max x 0 := by
  rcases le_or_gt x 0 with hx|hx
  · simp [max_eq_right hx,cut_zero hx]
  rw [max_eq_left hx.le]
  refine ⟨(cut_positive hx).le,?_,cut_le hx.le⟩
  rcases le_or_gt x 1 with hx'|hx'
  · exact (sub_nonpos.mpr hx').trans (cut_positive hx).le
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (smoothTransition.continuous.intervalIntegrable 0 1)
    (smoothTransition.continuous.intervalIntegrable 1 x)
  have h : ∫ s in (1:ℝ)..x, smoothTransition s = x-1 := by
    have hj : (∫ s in (1:ℝ)..x, smoothTransition s) = ∫ _s in (1:ℝ)..x, (1:ℝ) := by
      rw [intervalIntegral.integral_of_le hx'.le,intervalIntegral.integral_of_le hx'.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => smoothTransition.one_of_one_le hs.1.le
    simpa using hj
  rw [h] at hi
  unfold cut; rw [←hi]; exact le_add_of_nonneg_left (cut_positive zero_lt_one).le

theorem cutoff_mul_smooth {χ u : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo 0 1)
    (hu : ContDiffOn ℝ ∞ u (Ioo 0 1)) : ContDiff ℝ ∞ (fun r => χ r*u r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · exact hc.contDiffAt.mul ((hu x hx).contDiffAt (isOpen_Ioo.mem_nhds hx))
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport χ from fun h => hx (hs h))
    apply contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    change χ y = 0 at hy
    simp [hy]

theorem cut_test (u : radialTests) (v : ℝ → ℝ)
    (hv : ContDiffOn ℝ ∞ v (Ioo 0 1)) (hp : ∀ x, 0 ≤ v x) :
    (fun r => cut (u.val r - v r)) ∈ radialTests := by
  have hs : tsupport (fun r => cut (u.val r - v r)) ⊆ tsupport u.val := by
    apply closure_mono
    intro r hr
    exact fun h => hr (cut_zero (by change u.val r = 0 at h; linarith [hp r]))
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hs.trans u.property.2⟩
  intro x
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · exact cut_smooth.contDiffAt.comp x
      (u.property.1.contDiffAt.sub ((hv x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)))
  · apply contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (u.property.2 (hs h)))


theorem smooth_positive_dense (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (∀ r, 0 ≤ f r) →
      nonnegativeRadial (T (regularRadial f hf.continuous))) :
    ∀ f : RealRadialL2, nonnegativeRadial f → nonnegativeRadial (T f) := by
  intro f hf
  let Q : Set RealRadialL2 := {x | nonnegativeRadial (T x)}
  have hQ : IsClosed Q := nonnegativeRadial_isClosed.preimage T.continuous
  have hmap : MapsTo (Lp.posPart : RealRadialL2 → RealRadialL2)
      (Set.range radialTestEmbedding) Q := by
    rintro _ ⟨u, rfl⟩
    apply hQ.closure_eq ▸ show Lp.posPart (radialTestEmbedding u) ∈ closure Q from ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a := ε/2
    have ha : 0 < a := by unfold a; linarith
    let g := fun r => a * cut (u.val r/a)
    have hg : ContDiff ℝ ∞ g := contDiff_const.mul (cut_smooth.comp (u.property.1.div_const a))
    let x := Lp.posPart (radialTestEmbedding u)
    let y := regularRadial g hg.continuous
    refine ⟨y,hT g hg (fun r => mul_nonneg ha.le (cut_bounds _).1),?_⟩
    have hb : ‖x-y‖^2 ≤ a^2 := by
      have hnorm := (Lp.memLp (x-y)).integrable_sq
      rw [←real_inner_self_eq_norm_sq,L2.inner_def]
      have hi : Integrable (fun r => (a:ℝ)^2) radialMeasure :=
        continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hi' : Integrable (fun r => inner ℝ ((x-y) r) ((x-y) r)) radialMeasure := by
        simpa [pow_two] using hnorm
      have hconst : (∫ _r, a^2 ∂radialMeasure) = a^2 := by
        simp [radialMeasure,integral_const]
      refine (integral_mono_ae hi' hi ?_).trans hconst.le
      filter_upwards [Lp.coeFn_sub x y,Lp.coeFn_posPart (radialTestEmbedding u),
        regularRadial_coe g hg.continuous,radialTestEmbedding_coe u] with r hsub hx hy hu
      change x r = _ at hx
      change y r = _ at hy
      rw [hsub,Pi.sub_apply,hx,hu,hy]
      simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
      have h := (cut_bounds (u.val r/a)).2
      have he : max (u.val r /a) 0 = max (u.val r) 0 /a := by
        rw [←max_div_div_right ha.le,zero_div]
      rw [he] at h
      have hu₁ : g r ≤ max (u.val r) 0 := by
        rw [show g r = _ from mul_comm _ _]
        exact (le_div_iff₀ ha).mp h.2
      have hu₂ : max (u.val r) 0 ≤ g r + a := by
        have hh := (div_le_iff₀ ha).mp (sub_le_iff_le_add.mp h.1)
        unfold g
        linarith
      exact pow_le_pow_left₀ (sub_nonneg.mpr hu₁) (by linarith) 2
    rw [dist_eq_norm]
    change ‖x-y‖ < ε
    have : ‖x-y‖ ≤ a := (sq_le_sq₀ (norm_nonneg _) ha.le).mp hb
    unfold a at this
    linarith
  have h := map_mem_closure Lp.continuous_posPart (radialTestRange_dense f) hmap
  rw [hQ.closure_eq, (nonnegativeRadial_iff_posPart f).mp hf] at h
  exact h

end UV.SpinGap
