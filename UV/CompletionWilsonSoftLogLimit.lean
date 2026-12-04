import UV.CompletionWilsonSoftLogCalculus
import Lean.Util.CollectAxioms

/-! Removing the cutoff in the actual normalized Wilson logarithm.

Nonvanishing at zero supplies a common local logarithm branch for all
sufficiently large cutoffs. Local uniform convergence is applied on a
compact two-source neighborhood before Cauchy differentiation. This
identifies the mixed derivative of the infinite ordinary restored
Fredholm source itself with the previously estimated routed traces.
-/

noncomputable section
open Matrix MeasureTheory Finset Filter Set Metric
open scoped Topology ComplexConjugate ComplexInnerProductSpace Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

/-- A locally normalized logarithm can be differentiated through the
actual joint cutoff/source limit. The common logarithm neighborhood
is constructed from the nonzero limiting normalization. -/
theorem soft_locally_uniform_mixed_log {I : Type*}
    (F : Finset I → ℂ × ℂ → ℂ) (G : ℂ × ℂ → ℂ)
    (hF : ∀ s, ContDiff ℂ 2 (F s)) (hG : Continuous G)
    (point : ∀ z, Tendsto (fun s => F s z) atTop (𝓝 (G z)))
    (joint : ∀ z, Tendsto (fun p : Finset I × (ℂ × ℂ) => F p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (G z)))
    (hn : G (0, 0) ≠ 0) :
    Tendsto (fun s => deriv (fun x : ℂ => deriv
      (fun y : ℂ => -Complex.log (F s (x, y) / F s (0, 0))) 0) 0) atTop
      (𝓝 (deriv (fun x : ℂ => deriv
        (fun y : ℂ => -Complex.log (G (x, y) / G (0, 0))) 0) 0)) := by
  classical
  let A := fun z : ℂ × ℂ => G z / G (0, 0)
  let AF := fun (s : Finset I) (z : ℂ × ℂ) => F s z / F s (0, 0)
  have hp (z : ℂ × ℂ) : Tendsto (fun s => AF s z) atTop (𝓝 (A z)) :=
    (point z).div (point (0, 0)) hn
  have hj (z : ℂ × ℂ) : Tendsto (fun p : Finset I × (ℂ × ℂ) => AF p.1 p.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (A z)) :=
    (joint z).div ((point (0, 0)).comp tendsto_fst) hn
  have uniform : TendstoLocallyUniformlyOn AF A atTop univ := by
    apply locally_uniform_of_joint
    · intro z _; exact hp z
    · intro z _; rw [nhdsWithin_univ]; exact hj z
  have hc : Continuous A := hG.div_const _
  have a0 : A (0, 0) = 1 := by simp only [A, div_self hn]
  have near : {z : ℂ × ℂ | ‖A z - 1‖ < 1 / 4} ∈ 𝓝 (0, 0) := by
    have hb : ball (1 : ℂ) (1 / 4) ∈ 𝓝 (A (0, 0)) := by
      rw [a0]
      exact ball_mem_nhds _ (by norm_num)
    simpa only [Set.preimage_setOf_eq, mem_ball, dist_eq_norm] using
      hc.continuousAt.preimage_mem_nhds hb
  obtain ⟨r, hr, hnear⟩ := nhds_basis_closedBall.mem_iff.mp near
  let X : Set ℂ := ball 0 r
  let U : Set (ℂ × ℂ) := X ×ˢ X
  have hX : IsOpen X := isOpen_ball
  have hU : IsOpen U := hX.prod hX
  have sub : U ⊆ closedBall ((0 : ℂ), (0 : ℂ)) r := by
    rw [← closedBall_prod_same]
    exact Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have actualRegion (z : ℂ × ℂ) (hz : z ∈ U) : A z ∈ Complex.slitPlane := by
    have he : ‖A z - 1‖ < 1 := lt_trans (hnear (sub hz)) (by norm_num)
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one he
  have compactUniform : TendstoUniformlyOn AF A atTop (closedBall ((0 : ℂ), (0 : ℂ)) r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).mp
      (uniform.mono (subset_univ _))
  have close := (Metric.tendstoUniformlyOn_iff.mp compactUniform) (1 / 4) (by norm_num)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp close
  let cut := fun s : Finset I => s ∪ s₀
  have cutTop : Tendsto cut atTop atTop := by
    apply Monotone.tendsto_atTop_atTop
    · intro s t hst; exact Finset.union_subset_union hst Finset.Subset.rfl
    · intro s; exact ⟨s, Finset.subset_union_left⟩
  have finiteRegion (s : Finset I) (z : ℂ × ℂ) (hz : z ∈ U) : AF (cut s) z ∈ Complex.slitPlane := by
    have hd := hs₀ (cut s) Finset.subset_union_right z (sub hz)
    have hdist : ‖AF (cut s) z - A z‖ < 1 / 4 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hd
    have ht := dist_triangle (AF (cut s) z) (A z) 1
    simp only [dist_eq_norm] at ht
    have ha : ‖A z - 1‖ < 1 / 4 := hnear (sub hz)
    have hb : ‖AF (cut s) z - 1‖ < 1 := by linarith only [ha, hdist, ht]
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hb
  have logUniform : TendstoLocallyUniformlyOn
      (fun s z => -Complex.log (AF (cut s) z)) (fun z => -Complex.log (A z)) atTop U := by
    apply locally_uniform_of_joint
    · intro z hz
      exact ((hp z).comp cutTop).clog (actualRegion z hz) |>.neg
    · intro z hz
      rw [hU.nhdsWithin_eq hz]
      exact ((hj z).comp ((cutTop.comp tendsto_fst).prodMk tendsto_snd)).clog
        (actualRegion z hz) |>.neg
  have smooth (s : Finset I) : ContDiff ℂ 2 (AF (cut s)) := (hF (cut s)).div_const _
  have dy (s : Finset I) (x y : ℂ) : HasDerivAt
      (fun v : ℂ => AF (cut s) (x, v)) (deriv (fun v : ℂ => AF (cut s) (x, v)) y) y :=
    ((((smooth s).differentiable (by norm_num)).comp
      (by fun_prop : Differentiable ℂ (fun v : ℂ => (x, v)))) y).hasDerivAt
  have holY (s : Finset I) (x : ℂ) (hx : x ∈ X) :
      DifferentiableOn ℂ (fun y => -Complex.log (AF (cut s) (x, y))) X := by
    intro y hy
    exact ((dy s x y).clog (finiteRegion s (x, y) ⟨hx, hy⟩)).neg.differentiableAt.differentiableWithinAt
  have holXY (s : Finset I) (y : ℂ) (hy : y ∈ X) :
      DifferentiableOn ℂ (fun x => deriv (fun v => -Complex.log (AF (cut s) (x, v))) y) X := by
    have numerator := (soft_partial_source_holomorphic (smooth s) y).differentiableOn (s := X)
    have denominator := (((smooth s).differentiable (by norm_num)).comp
      (by fun_prop : Differentiable ℂ (fun x : ℂ => (x, y)))).differentiableOn (s := X)
    have hquot := (numerator.div denominator (fun x hx =>
      Complex.slitPlane_ne_zero (finiteRegion s (x, y) ⟨hx, hy⟩))).neg
    apply hquot.congr
    intro x hx
    exact ((dy s x y).clog (finiteRegion s (x, y) ⟨hx, hy⟩)).neg.deriv
  have mixed := mixed_derivative_sections hX hX logUniform holY holXY
    (show (0 : ℂ) ∈ X from mem_ball_self hr) (show (0 : ℂ) ∈ X from mem_ball_self hr)
  apply mixed.congr'
  filter_upwards [eventually_ge_atTop s₀] with s hs
  simp only [cut, Finset.union_eq_left.mpr hs, AF]

theorem soft_nonlinear_weight_continuous {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) :
    Continuous (softNonlinearWeight hR M w e h probe q) := by
  have hc := (soft_restored_source_contDiff hR M w e h probe q).continuous
  exact (Complex.continuous_exp.comp hc.fst).mul (hs_det_continuous.comp hc.snd)

theorem soft_nonlinear_log_mixed_sections {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) :
    Tendsto (fun s : Finset TorusMode => deriv (fun x : ℂ => deriv
      (fun y : ℂ => -Complex.log
        (softNonlinearCutWeight hR M w e h probe q (spinBox s) (x, y) /
          softNonlinearCutWeight hR M w e h probe q (spinBox s) (0, 0))) 0) 0) atTop
      (𝓝 (deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
        (softNonlinearWeight hR M w e h probe q (x, y) /
          softNonlinearWeight hR M w e h probe q (0, 0))) 0) 0)) := by
  apply soft_locally_uniform_mixed_log
  · intro s
    exact contDiff_infty.mp (soft_nonlinear_cut_weight_contDiff hR M w e h probe q (spinBox s)) 2
  · exact soft_nonlinear_weight_continuous hR M w e h probe q
  · intro z
    exact restored_cut_joint spin_exhaust tendsto_const_nhds
  · intro z
    exact restored_cut_joint (spin_exhaust.comp tendsto_fst)
      ((soft_restored_source_contDiff hR M w e h probe q).continuous.continuousAt.tendsto.comp tendsto_snd)
  · exact soft_zero_weight_ne_zero hR hw hM e h hh probe q

def softNonlinearResponse {R : ℝ} (hR : 1 ≤ R)
    (M w e : ℝ) (h : Fin 4 → ℝ) (probe : Fin 4) (q : TorusMode) : ℝ :=
  (deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
    (softNonlinearWeight hR M w e h probe q (x, y) /
      softNonlinearWeight hR M w e h probe q (0, 0))) 0) 0).re /
    (2 * Real.pi * R) ^ 4

/-- Identification of the source's actual infinite mixed derivative
with its absolutely convergent physical exchange/contact remainder and
the prescribed displaced principal contact. -/
theorem soft_nonlinear_response_eq {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q probe = 0) :
    softNonlinearResponse hR M w e h probe q = routedResponse R M w e h probe q := by
  have hc := ((Complex.continuous_re.tendsto _).comp
    (soft_nonlinear_log_mixed_sections hR hw hM e h hh probe q)).div_const ((2 * Real.pi * R) ^ 4)
  exact tendsto_nhds_unique hc (soft_restored_cut_response_limit hR hw hM e h hh probe q hq)

theorem soft_nonlinear_response_estimate {w : ℝ} (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R M : ℝ} (hR : 1 ≤ R), 8 * (1 + w) ≤ M →
      ∀ (e : ℝ) (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ (probe : Fin 4) (q : TorusMode), q probe = 0 →
      |softNonlinearResponse hR M w e h probe q +
        (4 * e ^ 2 * w * (h probe) ^ 2 / M) * boxKernel R (h probe)| ≤ C * e ^ 2 / M ^ 2 := by
  obtain ⟨C, hC, hb⟩ := actual_remainder_budget hw
  refine ⟨C, hC, ?_⟩
  intro R M hR hM e h hh probe q hq
  rw [soft_nonlinear_response_eq hR hw hM e h hh probe q hq, routedResponse]
  rw [show -(4 * e ^ 2 * w * (h probe) ^ 2 / M) * boxKernel R (h probe) +
      (∑' k, remainderTerms R M w e h probe q k).re / (2 * Real.pi * R) ^ 4 +
      (4 * e ^ 2 * w * (h probe) ^ 2 / M) * boxKernel R (h probe) =
      (∑' k, remainderTerms R M w e h probe q k).re / (2 * Real.pi * R) ^ 4 by ring]
  have hv : 0 < (2 * Real.pi * R) ^ 4 := by
    have hRp : 0 < R := zero_lt_one.trans_le hR
    positivity
  rw [abs_div, abs_of_pos hv]
  exact (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm (hb hR hM e h hh probe q).1)) hv.le).trans
      (hb hR hM e h hh probe q).2

theorem soft_nonlinear_response_sign {w : ℝ} (hw : 0 < w) :
    ∃ M₀ c : ℝ, 0 < M₀ ∧ 0 < c ∧ ∀ {R M : ℝ} (hR : 1 ≤ R), M₀ ≤ M →
      ∀ (e : ℝ) (h : Fin 4 → ℝ), (∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ (probe : Fin 4) (q : TorusMode), q probe = 0 →
      softNonlinearResponse hR M w e h probe q ≤ -(c * e ^ 2 / M) := by
  obtain ⟨M₀, c, hM₀, hc, hb⟩ := routed_response_sign hw
  refine ⟨max M₀ (8 * (1 + w)), c, hM₀.trans_le (le_max_left _ _), hc, ?_⟩
  intro R M hR hM e h hh probe q hq
  rw [soft_nonlinear_response_eq hR hw.le ((le_max_right _ _).trans hM) e h hh probe q hq]
  exact hb hR ((le_max_left _ _).trans hM) e h hh probe q

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson infinite-source logarithm audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_locally_uniform_mixed_log,
    `UV.WilsonSoft.soft_nonlinear_weight_continuous,
    `UV.WilsonSoft.soft_nonlinear_log_mixed_sections,
    `UV.WilsonSoft.soft_nonlinear_response_eq,
    `UV.WilsonSoft.soft_nonlinear_response_estimate,
    `UV.WilsonSoft.soft_nonlinear_response_sign]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson infinite-source logarithm root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson infinite-source logarithm axiom {dependency}"
  Lean.logInfo m!"Wilson infinite-source logarithm roots passed: {roots.size}"
  Lean.logInfo m!"Wilson infinite-source logarithm namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson infinite-source logarithm transitive axioms: {state.axioms.toList}"
