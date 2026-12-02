import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

/-! The branch obstruction of every stretched exponential with exponent
strictly between zero and one.  It is proved from the positive real ray:
no differentiable germ may agree there with the actual source profile.
Thus the result does not arise from a convention for values on the cut. -/

noncomputable section
open Filter Set
open scoped Topology

namespace UV

theorem stretched_exponential_no_real_differentiable_extension
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ¬ ∃ F : ℝ → ℝ, DifferentiableAt ℝ F 0 ∧
      (∀ᶠ x : ℝ in 𝓝[>] 0, F x = Real.exp (-(x ^ r))) := by
  rintro ⟨F, hF, he⟩
  have hp : 1 < 1 / r := (one_lt_div hr).mpr hr1
  have hinner : HasDerivAt (fun t : ℝ => t ^ (1 / r)) 0 0 := by
    have h := Real.hasDerivAt_rpow_const (x := 0) (p := 1 / r) (Or.inr hp.le)
    simpa only [Real.zero_rpow (by linarith : 1 / r - 1 ≠ 0), mul_zero] using h
  have hd : HasDerivAt (fun t : ℝ => F (t ^ (1 / r))) 0 0 := by
    have hD : HasDerivAt F (deriv F 0) ((0 : ℝ) ^ (1 / r)) := by
      simpa only [Real.zero_rpow (ne_of_gt (by positivity : (0 : ℝ) < 1 / r))] using hF.hasDerivAt
    simpa only [mul_zero] using hD.comp 0 hinner
  have hpath : Tendsto (fun t : ℝ => t ^ (1 / r)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Real.zero_rpow (ne_of_gt (by positivity : (0 : ℝ) < 1 / r))] using
        hinner.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos ht _
  have heq : (fun t : ℝ => F (t ^ (1 / r))) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => Real.exp (-t)) := by
    filter_upwards [hpath.eventually he, self_mem_nhdsWithin] with t ht hpos
    rw [ht, ← Real.rpow_mul hpos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
  have hdE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  have he0 : F 0 = 1 := by
    have hlimF := (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    have hlimE : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
      simpa using hdE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow (ne_of_gt (by positivity : (0 : ℝ) < 1 / r))] using
      tendsto_nhds_unique hlimF hlimE
  have hdEzero : HasDerivWithinAt (fun t : ℝ => Real.exp (-t)) 0 (Ioi 0) 0 := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq heq.symm
    simpa only [Real.zero_rpow (ne_of_gt (by positivity : (0 : ℝ) < 1 / r)),
      neg_zero, Real.exp_zero] using he0.symm
  have hh := (hdEzero.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (hdE.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))
  norm_num at hh

/-- Even agreement only on the positive real side rules out every
holomorphic extension at zero, for the full source range `0 < r < 1`. -/
theorem stretched_exponential_no_holomorphic_extension
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ¬ ∃ F : ℂ → ℂ, DifferentiableAt ℂ F 0 ∧
      (∀ᶠ x : ℝ in 𝓝[>] 0, F (x : ℂ) = (Real.exp (-(x ^ r)) : ℂ)) := by
  rintro ⟨F, hF, he⟩
  apply stretched_exponential_no_real_differentiable_extension hr hr1
  refine ⟨fun x => (F (x : ℂ)).re,
    hF.hasDerivAt.real_of_complex.differentiableAt, ?_⟩
  filter_upwards [he] with x hx
  simpa only [Complex.ofReal_re] using congrArg Complex.re hx

/-- No meromorphic germ can agree even just along the positive real ray.
The finite nonzero ray limit forces meromorphic order zero, so such a germ
would give the already excluded holomorphic extension. -/
theorem stretched_exponential_no_meromorphic_extension
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ¬ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
      (∀ᶠ x : ℝ in 𝓝[>] 0, F (x : ℂ) = (Real.exp (-(x ^ r)) : ℂ)) := by
  rintro ⟨F, hF, he⟩
  have hpath : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa only [mem_compl_iff, mem_singleton_iff] using Complex.ofReal_ne_zero.mpr hx.ne'
  have hf : Tendsto (fun x : ℝ => F (x : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
    have hc : Continuous (fun x : ℝ => (Real.exp (-(x ^ r)) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hr.le).neg.rexp)
    have ht : Tendsto (fun x : ℝ => (Real.exp (-(x ^ r)) : ℂ))
        (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      simpa only [Real.zero_rpow hr.ne', neg_zero, Real.exp_zero, Complex.ofReal_one] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.congr' (he.mono (fun _ h => h.symm))
  have ho : meromorphicOrderAt F 0 = 0 := by
    rcases lt_trichotomy (meromorphicOrderAt F 0) 0 with hneg | heq | hpos
    · have ht := (tendsto_norm_atTop_iff_cobounded.mpr
        (tendsto_cobounded_of_meromorphicOrderAt_neg hneg)).comp hpath
      exact False.elim (not_tendsto_atTop_of_tendsto_nhds hf.norm ht)
    · exact heq
    · have ht := (tendsto_zero_of_meromorphicOrderAt_pos hpos).comp hpath
      have hbad := tendsto_nhds_unique hf ht
      norm_num at hbad
  obtain ⟨g, hg, _hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff (n := 0) hF).mp ho
  apply stretched_exponential_no_holomorphic_extension hr hr1
  refine ⟨g, hg.differentiableAt, ?_⟩
  filter_upwards [hpath.eventually hfg, he] with x hgx hx
  simp only [sub_zero, zpow_zero, one_smul] at hgx
  exact hgx.symm.trans hx

def stretchedExponentialComplex (r : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ (r : ℂ)))

theorem stretchedExponentialComplex_ofReal (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    stretchedExponentialComplex r (x : ℂ) = (Real.exp (-(x ^ r)) : ℂ) := by
  rw [stretchedExponentialComplex, ← Complex.ofReal_cpow hx,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]

theorem stretchedExponentialComplex_differentiableOn_slitPlane (r : ℝ) :
    DifferentiableOn ℂ (stretchedExponentialComplex r) Complex.slitPlane := by
  intro z hz
  exact ((Complex.hasStrictDerivAt_cpow_const (c := (r : ℂ)) hz).hasDerivAt.neg.cexp).differentiableAt.differentiableWithinAt

theorem stretchedExponentialComplex_continuousAt_zero {r : ℝ} (hr : 0 < r) :
    ContinuousAt (stretchedExponentialComplex r) 0 := by
  exact Complex.continuous_exp.continuousAt.comp
    ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by norm_num))
      (by simpa using hr)).neg)

theorem stretchedExponentialComplex_not_differentiableAt_zero
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ¬ DifferentiableAt ℂ (stretchedExponentialComplex r) 0 := by
  intro hd
  apply stretched_exponential_no_holomorphic_extension hr hr1
  refine ⟨stretchedExponentialComplex r, hd, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact stretchedExponentialComplex_ofReal r hx.le

/-- The actual continuous principal profile is not even meromorphic at
the endpoint: a meromorphic continuous function would be analytic there. -/
theorem stretchedExponentialComplex_not_meromorphicAt_zero
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ¬ MeromorphicAt (stretchedExponentialComplex r) 0 := by
  intro hm
  exact stretchedExponentialComplex_not_differentiableAt_zero hr hr1
    (hm.analyticAt (stretchedExponentialComplex_continuousAt_zero hr)).differentiableAt

end UV
