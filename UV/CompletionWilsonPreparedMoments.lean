import UV.WilsonPhotonSpatialMarks
import Lean.Util.CollectAxioms

/-! The actual compact Wilson field under an arbitrary prepared duration law.

Every moment is derived from the same Gaussian interval feature and the
inverse moments of the supplied common law.  The geometry may be
correlated with the duration.  The fixed-distance bridge law is not
substituted for an eigenmode or heat-state preparation.
-/

noncomputable section
namespace UV.WilsonCharge
open MeasureTheory ProbabilityTheory Matrix Real Set Filter
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ENNReal NNReal Topology

open private UV.WilsonCharge.rearrange from UV.WilsonPhotonSpatialMarks

private abbrev M := normalizedTorusVolume
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {S : Type*} [MeasurableSpace S]

omit [DecidableEq ι] in
theorem prepared_line_std_moment {μ : Measure S}
    (L : S→VisitDepth)
    (inverse : ∀ s : ℝ, 0≤s → Integrable (fun y => (L y:ℝ)^(-s)) μ)
    (t : ι→S→IntervalSlot) (mt : ∀ i, Measurable (t i)) (same : ∀ i y,(t i y).2.1=L y)
    (c : ι→ℝ) {s : ℝ} (hs : 0≤s) :
    Integrable (fun y => (√(lineVariance c (fun i => t i y):ℝ))^s) μ := by
  let C := (∑ i,|c i|)^2*(8*312*(1+|wilsonAxisSum|))
  have hc : 0≤C := by dsimp [C]; positivity
  have vm : Measurable (fun y => ‖lineFeature c (fun i => t i y)‖^2) := by
    apply Measurable.pow_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.norm
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (photon_feature_strong.comp_measurable (mt i)).const_smul (c i)
  have h := (show Integrable (fun y => (L y:ℝ)^(-s/4)) μ from by
    simpa only [neg_div] using inverse (s/4) (by positivity)).const_mul (C^(s/2))
  apply h.mono' ((continuous_sqrt.measurable.comp vm).pow_const _).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  let v := (lineVariance c (fun i => t i y):ℝ)
  have hv : 0≤v := (lineVariance c _).coe_nonneg
  have hL : 0≤(L y:ℝ) := (L y).2.le
  change ‖(√v)^s‖≤C^(s/2)*(L y:ℝ)^(-s/4)
  rw [Real.norm_of_nonneg (rpow_nonneg (sqrt_nonneg _) _),sqrt_eq_rpow,←rpow_mul hv]
  have bd : v ≤ C/√(L y:ℝ) := shared_line_variance_bound c _ _ (fun i => same i y)
  rw [show (1/(2:ℝ))*s=s/2 by ring]
  apply (rpow_le_rpow hv bd (by positivity : 0≤s/2)).trans_eq
  rw [div_rpow hc (sqrt_nonneg _) _,sqrt_eq_rpow,←rpow_mul hL,div_eq_mul_inv,←rpow_neg hL]
  congr 2
  ring

/-- All absolute moments of any finite real linear combination of the
actual interval readouts survive mixing over the supplied common duration law.
Coefficients may have either orientation and the slots may coincide. -/
theorem prepared_line_moments {μ : Measure S} {ν : Measure PhotonSample}
    [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hm : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : ι→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t))
    (L : S→VisitDepth)
    (inverse : ∀ s : ℝ, 0≤s → Integrable (fun y => (L y:ℝ)^(-s)) μ)
    (t : ι→S→IntervalSlot) (mt : ∀ i,Measurable (t i)) (same : ∀ i y,(t i y).2.1=L y)
    (c : ι→ℝ) {p : ℝ≥0∞} [Fact (1≤p)] (hp : p≠∞) (n : ℕ) :
    MemLp (fun z : S×PhotonSample => |c ⬝ᵥ (fun i => Z (t i z.1) z.2)|^n) p (μ.prod ν) := by
  let X (z : S×PhotonSample) := c ⬝ᵥ (fun i => Z (t i z.1) z.2)
  have hX : Measurable X := (show Measurable (fun x : ι→ℝ => c ⬝ᵥ x) by fun_prop).comp
    (measurable_pi_lambda _ fun i => hm.comp (((mt i).comp measurable_fst).prodMk measurable_snd))
  apply mixed_interval_moments hX (fun y => lineVariance c (fun i => t i y))
    (.of_forall (fun y => physical_line_law hm marg c (fun i => t i y))) hp _ n
  intro j
  exact prepared_line_std_moment L inverse t mt same c (by positivity)


theorem inverse_prepared_spatial_moments
    (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ]
    (inverse : ∀ s : ℝ, 0≤s → Integrable (fun y : WilsonGeometry => (y.1:ℝ)^(-s)) ρ)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (marg : ∀ t : Unit→IntervalSlot, ν.map (fun z i => Z (t i) z)=
      (formCovariance PhotonHilbert).law (photonFeature ∘ t)) :
    let μ := ρ.prod ν
    (∀ j b (n : ℕ), MemLp (fun q : PreparedSample×Torus => |preparedInterval Z q.1 j b q.2|^n) 2 (μ.prod M)) ∧
      ∀ᵐ y ∂μ, ∀ j b (n : ℕ), MemLp (fun x => |preparedInterval Z y j b x|^n) 2 M := by
  intro μ
  have inv : ∀ s : ℝ, 0≤s → Integrable (fun q : WilsonGeometry×Torus => (q.1.1:ℝ)^(-s)) (ρ.prod M) :=
    fun s hs => (inverse s hs).comp_fst M
  have joint (j b) (n : ℕ) : MemLp (fun q : PreparedSample×Torus => |preparedInterval Z q.1 j b q.2|^n) 2 (μ.prod M) := by
    let c := fun _ : Unit => (if b then 1 else -1 : ℝ)
    let T := fun _ : Unit => preparedSlot j b
    have m := prepared_line_moments hZ marg _ inv T (fun _ => prepared_slot_measurable j b) (fun _ _ => rfl) c (p:=2) (by norm_num) n
    apply (m.comp_measurePreserving (UV.WilsonCharge.rearrange ρ ν)).ae_eq
    exact .of_forall (fun q => by simp [preparedInterval,dotProduct,c,T])
  refine ⟨joint,ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun b => ae_all_iff.mpr (fun n => ?_)))⟩
  have m := joint j b n
  have sq := m.integrable_sq
  filter_upwards [sq.prod_right_ae] with y hy
  have my : Measurable (fun x => |preparedInterval Z y j b x|^n) :=
    (((prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)).abs).pow_const _
  apply (memLp_two_iff_integrable_sq my.aestronglyMeasurable).mpr hy


end UV.WilsonCharge

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Prepared Wilson moment audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonCharge.prepared_line_std_moment,
    `UV.WilsonCharge.prepared_line_moments,
    `UV.WilsonCharge.inverse_prepared_spatial_moments]
  for name in roots do
    unless env.contains name do throwError "Missing prepared Wilson moment root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved prepared Wilson moment axiom {dependency}"
  Lean.logInfo m!"Prepared Wilson moment roots passed: {roots.size}"
  Lean.logInfo m!"Prepared Wilson moment namespace audit passed: {names.length}"
  Lean.logInfo m!"Prepared Wilson moment transitive axioms: {state.axioms.toList}"
