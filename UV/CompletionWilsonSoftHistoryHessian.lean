import UV.CompletionWilsonSoftHistoryJets
import Lean.Util.CollectAxioms

/-! The actual Wilson history Hessian and its return transfer.

The normalized positive history law is the one constructed from the
actual zero-source Fredholm weight. Both one-photon derivatives vanish
before averaging. Consequently the negative logarithm of the actual
history partition has the weighted average Hessian, with no covariance
correction. The existing uniform physical estimate and independent
return limit then apply to this constructed law.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softHistoryResponse {R : ℝ} (hR : 1 ≤ R) (M w e : ℝ)
    (probe : Fin 4) (q : TorusMode) (ν : Measure SoftHistory) : ℝ :=
  (deriv (fun x : ℂ => deriv (fun y : ℂ => -Complex.log
    (softHistoryPartition hR M w e probe q ν (x, y) /
      softHistoryPartition hR M w e probe q ν (0, 0))) 0) 0).re /
    (2 * Real.pi * R) ^ 4

private theorem soft_div_re_of_real_weight (v z : ℂ) (hz : z.im = 0) :
    (v / z).re = v.re / z.re := by
  have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hz)
  calc
    (v / z).re = (v / (z.re : ℂ)).re := congrArg (fun d : ℂ => (v / d).re) he
    _ = v.re / z.re := Complex.div_ofReal_re _ _

theorem soft_nonlinear_weighted_hessian {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (e : ℝ) (h : Fin 4 → ℝ) (hh : ∀ j, h j ∈ Icc (1 : ℝ) 2)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0) :
    (softNonlinearWeight hR M w e h probe q (0, 0)).re *
        softNonlinearResponse hR M w e h probe q =
      -(deriv (fun x : ℂ => deriv
        (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) 0) 0).re /
        (2 * Real.pi * R) ^ 4 := by
  have hp := soft_zero_weight_positive hR hw hM e h hh probe q
  have hn := soft_zero_weight_ne_zero hR hw hM e h hh probe q
  have hlog := soft_mixed_negative_log (F := softNonlinearWeight hR M w e h probe q) hn
    (soft_nonlinear_first_zero hR hw hM e h hh probe q hq ht)
    (fun x => (soft_weight_slice_holomorphic hR M w e h probe q).2 x 0)
    (soft_weight_partial_holomorphic hR M w e h probe q 0 0).hasDerivAt
    (soft_nonlinear_second_zero hR hw hM e h hh probe q hq ht).deriv
  simp only [zero_mul, zero_div, zero_sub] at hlog
  have hv : (2 * Real.pi * R) ^ 4 ≠ 0 := by
    have hRp : 0 < R := zero_lt_one.trans_le hR
    positivity
  unfold softNonlinearResponse
  rw [hlog]
  rw [Complex.neg_re, soft_div_re_of_real_weight _ _ hp.1]
  field_simp [hp.2.ne', hv]

theorem soft_history_response_integrable {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ)
    (probe : Fin 4) (q : TorusMode) (ht : q probe = 0)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    Integrable (fun h => softNonlinearResponse hR M w e h probe q)
      (softHistoryZeroLaw hR M w e probe q ν) := by
  letI := soft_history_zero_law_probability hR hw hM e probe q ν hν
  have hs := soft_history_zero_law_support hR M w e probe q ν hν
  exact (routed_response_integrable hR hw hM e probe q
    (softHistoryZeroLaw hR M w e probe q ν) hs).congr
      (hs.mono fun h hh => (soft_nonlinear_response_eq hR hw hM e h hh probe q ht).symm)

/-- The mixed derivative is taken after the actual history integral
and its logarithm. Its weight is derived from the actual zero-source
determinant, rather than specified as an unrelated probability law. -/
theorem soft_history_hessian_eq {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    softHistoryResponse hR M w e probe q ν =
      ∫ h, softNonlinearResponse hR M w e h probe q
        ∂softHistoryZeroLaw hR M w e probe q ν := by
  have hMp : 0 < M := by linarith
  have hp := soft_history_zero_partition_positive hR hw hM e probe q ν hν
  have hn : softHistoryPartition hR M w e probe q ν (0, 0) ≠ 0 := by
    intro he
    have hz := congrArg Complex.re he
    simp only [Complex.zero_re] at hz
    exact hp.2.ne' hz
  have hfirst := soft_history_first_zero hR hw hM e probe q hq ht ν hν
  have hmixed := soft_history_mixed_jet hR hMp hw e probe q ν hν 0 0
  have hlog := soft_mixed_negative_log (F := softHistoryPartition hR M w e probe q ν) hn hfirst.1
    (fun x => (soft_history_second_jet hR hMp hw e probe q ν hν x 0).2.differentiableAt)
    hmixed.2 hfirst.2.deriv
  simp only [zero_mul, zero_div, zero_sub] at hlog
  rw [soft_history_zero_law_integral hR hw hM e probe q ν hν]
  rw [integral_congr_ae (hν.mono fun h hh =>
    soft_nonlinear_weighted_hessian hR hw hM e h hh probe q hq ht)]
  let D (h : SoftHistory) := deriv (fun x : ℂ => deriv
    (fun y : ℂ => softNonlinearWeight hR M w e h probe q (x, y)) 0) 0
  have hre : (∫ h, (D h).re ∂ν) = (∫ h, D h ∂ν).re := integral_re hmixed.1
  rw [integral_div, integral_neg, hre]
  unfold softHistoryResponse
  rw [hlog]
  rw [Complex.neg_re, soft_div_re_of_real_weight _ _ hp.1]
  ring

theorem soft_history_response_eq_routed {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M) (e : ℝ)
    (probe : Fin 4) (q : TorusMode) (hq : q ≠ 0) (ht : q probe = 0)
    (ν : Measure SoftHistory) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ h ∂ν, ∀ j, h j ∈ Icc (1 : ℝ) 2) :
    softHistoryResponse hR M w e probe q ν =
      ∫ h, routedResponse R M w e h probe q ∂softHistoryZeroLaw hR M w e probe q ν := by
  rw [soft_history_hessian_eq hR hw hM e probe q hq ht ν hν]
  exact integral_congr_ae ((soft_history_zero_law_support hR M w e probe q ν hν).mono
    fun h hh => soft_nonlinear_response_eq hR hw hM e h hh probe q ht)

/-- The independent return-depth transfer preserves the uniform
large-mass sign of the actual history-integrated nonlinear source.
The history laws and the torus may vary along the soft limit. -/
theorem soft_history_return_response_sign {w : ℝ} (hw : 0 < w) :
    ∃ M₀ c : ℝ, 0 < M₀ ∧ 0 < c ∧ ∀ {M : ℝ}, M₀ ≤ M → ∀ (e : ℝ)
      (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ L ∂μ, 0 ≤ L) →
      ∀ {R p : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n), Tendsto p atTop (𝓝 0) →
      ∀ (probe : Fin 4) (q : ℕ → TorusMode), (∀ n, q n ≠ 0) → (∀ n, q n probe = 0) →
      ∀ (ν : ℕ → Measure SoftHistory), (∀ n, IsProbabilityMeasure (ν n)) →
      (∀ n, ∀ᵐ h ∂ν n, ∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ᶠ n in atTop,
        softHistoryResponse (hR n) M w e probe (q n) (ν n) *
          (∫ L, wilsonBoundaryTransfer L ((p n) ^ 2) ^ 2 ∂μ) ≤ -(c * e ^ 2 / M) := by
  obtain ⟨M₀, c, hM₀, hc, hb⟩ := averaged_routed_response_sign hw
  refine ⟨max M₀ (8 * (1 + w)), c, hM₀.trans_le (le_max_left _ _), hc, ?_⟩
  intro M hM e μ hμprob hμ R p hR hp probe q hq ht ν hνprob hν
  have hmass : 8 * (1 + w) ≤ M := (le_max_right _ _).trans hM
  let ξ : ℕ → Measure SoftHistory := fun n => softHistoryZeroLaw (hR n) M w e probe (q n) (ν n)
  have ξprob (n : ℕ) : IsProbabilityMeasure (ξ n) := by
    letI := hνprob n
    exact soft_history_zero_law_probability (hR n) hw.le hmass e probe (q n) (ν n) (hν n)
  have ξsupport (n : ℕ) : ∀ᵐ h ∂ξ n, ∀ j, h j ∈ Icc (1 : ℝ) 2 :=
    soft_history_zero_law_support (hR n) M w e probe (q n) (ν n) (hν n)
  filter_upwards [hb ((le_max_left _ _).trans hM) e μ hμ hR hp probe q ξ ξprob ξsupport] with n hn
  letI := hνprob n
  rw [soft_history_response_eq_routed (hR n) hw.le hmass e probe (q n) (hq n) (ht n) (ν n) (hν n)]
  exact hn

/-- The physical axial soft sequence has integer Fourier label one
and physical momentum `1/R`. Thus the transfer momentum and the actual
nonlinear source label are explicitly tied to the same torus. -/
theorem soft_history_axial_soft_sign {w : ℝ} (hw : 0 < w) :
    ∃ M₀ c : ℝ, 0 < M₀ ∧ 0 < c ∧ ∀ {M : ℝ}, M₀ ≤ M → ∀ (e : ℝ), e ≠ 0 →
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], (∀ᵐ L ∂μ, 0 ≤ L) →
      ∀ {R : ℕ → ℝ} (hR : ∀ n, 1 ≤ R n),
      Tendsto (fun n => 1 / R n) atTop (𝓝 0) →
      ∀ (axis probe : Fin 4), probe ≠ axis →
      ∀ (ν : ℕ → Measure SoftHistory), (∀ n, IsProbabilityMeasure (ν n)) →
      (∀ n, ∀ᵐ h ∂ν n, ∀ j, h j ∈ Icc (1 : ℝ) 2) →
      ∀ᶠ n in atTop,
        softHistoryResponse (hR n) M w e probe (fun j => if j = axis then 1 else 0) (ν n) *
          (∫ L, wilsonBoundaryTransfer L ((1 / R n) ^ 2) ^ 2 ∂μ) ≤ -(c * e ^ 2 / M) ∧
        -(c * e ^ 2 / M) < 0 := by
  obtain ⟨M₀, c, hM₀, hc, hb⟩ := soft_history_return_response_sign hw
  refine ⟨M₀, c, hM₀, hc, ?_⟩
  intro M hM e he μ hμprob hμ R hR hp axis probe hpaxis ν hνprob hν
  let q : TorusMode := fun j => if j = axis then 1 else 0
  have hq : q ≠ 0 := by
    intro hzero
    have hz := congrFun hzero axis
    norm_num [q] at hz
  have ht : q probe = 0 := by simp only [q, if_neg hpaxis]
  have hneg : -(c * e ^ 2 / M) < 0 := neg_lt_zero.mpr
    (div_pos (mul_pos hc (sq_pos_of_ne_zero he)) (hM₀.trans_le hM))
  exact (hb hM e μ hμ hR hp probe (fun _ => q) (fun _ => hq) (fun _ => ht)
    ν hνprob hν).mono fun _ hn => ⟨hn, hneg⟩

end UV.WilsonSoft

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Wilson actual history-Hessian audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonSoft.soft_nonlinear_weighted_hessian,
    `UV.WilsonSoft.soft_history_response_integrable,
    `UV.WilsonSoft.soft_history_hessian_eq,
    `UV.WilsonSoft.soft_history_response_eq_routed,
    `UV.WilsonSoft.soft_history_return_response_sign,
    `UV.WilsonSoft.soft_history_axial_soft_sign]
  for name in roots do
    unless env.contains name do throwError "Missing Wilson actual history-Hessian root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Wilson actual history-Hessian axiom {dependency}"
  Lean.logInfo m!"Wilson actual history-Hessian roots passed: {roots.size}"
  Lean.logInfo m!"Wilson actual history-Hessian namespace audit passed: {names.length}"
  Lean.logInfo m!"Wilson actual history-Hessian transitive axioms: {state.axioms.toList}"
