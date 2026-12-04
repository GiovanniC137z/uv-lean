import UV.CompletionWilsonPreparedMoments
import UV.WilsonChargeVacuumCoefficients
import Lean.Util.CollectAxioms

/-! Literal compact Wilson sources on an arbitrary common preparation.

The positive full weight is constructed as the limit of its actual
nonlinear finite matrices, including the restored first trace. Every
fixed electric derivative commutes with the carrier limit and the same
Gaussian/geometry integral. The coefficient identity retains the free
weight and the full ordered connected-loop partition formula.
-/

noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Matrix Finset Real
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal ComplexConjugate
private abbrev M := normalizedTorusVolume

/-- For every finite real charge order, differentiating the positive
partition commutes with both integration and removal of the charged
Fourier cutoff. No summation over charge orders is used. -/
theorem inverse_prepared_smooth_partition {m w g : ℝ} (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1)
    (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ]
    (inverse : ∀ s : ℝ, 0≤s → Integrable (fun y : WilsonGeometry => (y.1:ℝ)^(-s)) ρ) :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ρ.prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := fun s e y => (sampleWeight s m w g (h y) (preparedPhase e Z y)).re
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,Measurable (W e) ∧ Integrable (W e) μ ∧ 0<P e ∧
        ∀ y,Tendsto (fun s => F s e y) atTop (𝓝 (W e y))) ∧
      ContDiff ℝ (⊤:ℕ∞) P ∧ (∀ s,ContDiff ℝ (⊤:ℕ∞) (fun v => ∫ y,F s v y ∂μ)) ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
        iteratedDeriv n P e=∫ y,iteratedDeriv n (fun v => W v y) e ∂μ ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ y,F s v y ∂μ) e) atTop (𝓝 (iteratedDeriv n P e)) := by
  obtain ⟨ν,Z,prob,field,hZ,marg⟩ := physical_interval_field
  letI : IsProbabilityMeasure ν := prob
  let μ := ρ.prod ν
  let h (y : PreparedSample) j := (y.1.2 j:ℝ)
  let F := fun s e y => (sampleWeight s m w g (h y) (preparedPhase e Z y)).re
  have hlen (j : Fin 4) : Measurable (fun y => h y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have prep (e : ℝ) := measured_partition hm hw hg μ h hlen
    (fun y j => (y.1.2 j).2) (preparedPhase e Z)
    (prepared_phase_measurable e Z hZ)
    (fun _ _ _ => by simp [preparedPhase,phase_mark_norm])
    (fun _ _ _ => (phase_mark_zero_conj ..).symm)
  choose W cutW measW intW bounds lower upper posW intCut using prep
  have base (e : ℝ) : Measurable (W e) ∧ Integrable (W e) μ ∧
      0<∫ y,W e y ∂μ ∧
      (∀ y,Tendsto (fun s => sampleWeight s m w g (h y) (preparedPhase e Z y))
        atTop (𝓝 (W e y:ℂ))) ∧
      Tendsto (fun s => ∫ y,F s e y ∂μ) atTop (𝓝 (∫ y,W e y ∂μ)) :=
    ⟨measW e,intW e,posW e,cutW e,intCut e⟩
  let X := preparedInterval Z
  have mx (y : PreparedSample) (j b) : Measurable (X y j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  have ⟨joint,good⟩ := inverse_prepared_spatial_moments ρ inverse hZ (fun t => marg t)
  obtain ⟨C,hC,bd⟩ := all_sample_response_bounds m w g
  let B := fun n y => responseMajorant C (X y) n
  have bi (n) : Integrable (B n) μ := majorant_integrable joint hC n
  have path : ∀ᵐ y ∂μ,
      ContDiff ℝ (⊤:ℕ∞) (fun v => W v y) ∧
      (∀ s,ContDiff ℝ (⊤:ℕ∞) (fun v => F s v y)) ∧
      ∀ n e,‖iteratedDeriv n (fun v => W v y) e‖≤B n y ∧
        (∀ s,‖iteratedDeriv n (fun v => F s v y) e‖≤B n y) ∧
        Tendsto (fun s => iteratedDeriv n (fun v => F s v y) e) atTop (𝓝 (iteratedDeriv n (fun v => W v y) e)) := by
    filter_upwards [good] with y my
    let weight := chargeWeight m w g (h y) (mx y) my
    let cut := fun s v => sampleWeight s m w g (h y) (fun j b x => phaseMark 0 v (X y j b x))
    have readout (s : Finset TorusMode) (v : ℝ) : sampleWeight s m w g (h y) (preparedPhase v Z y)=cut s v :=
      congrArg (sampleWeight s m w g (h y)) (funext fun j => funext fun b => funext fun x => prepared_phase_readout ..)
    have eqW : (fun v => W v y)=(fun v => (weight v).re) := by
      funext v
      have same : (W v y:ℂ)=weight v := tendsto_nhds_unique ((base v).2.2.2.1 y)
        ((sample_weight_hs_limit m w g (h y) (mx y) my v).congr (fun s => (readout s v).symm))
      exact congrArg Complex.re same
    have eqF (s) : (fun v => F s v y)=(fun v => (cut s v).re) :=
      funext fun v => congrArg Complex.re (readout s v)
    obtain ⟨sw,lim⟩ := all_sample_charge_orders m w g (h y) (mx y) my
    have cf (s) : ContDiff ℝ (⊤:ℕ∞) (cut s) := by
      change ContDiff ℝ _ (fun v => sampleWeight s m w g (h y) (fun j b x => phaseMark 0 v (X y j b x)))
      rw [sample_curve_cut m w g (h y) (mx y) my s]
      exact ((cut_regular _).restrict_scalars ℝ).comp (physical_source_smooth m w g (h y) (mx y) my).1
    rw [eqW]
    refine ⟨Complex.reCLM.contDiff.comp sw,fun s => (eqF s).symm ▸ Complex.reCLM.contDiff.comp (cf s),?_⟩
    intro n e
    have bound := bd (h y) (fun j => (y.1.2 j).2) (mx y) my n e
    rw [real_part_marks sw]
    refine ⟨(Complex.abs_re_le_norm _).trans bound.2,fun s => ?_,?_⟩
    · rw [eqF,real_part_marks (cf s)]; exact (Complex.abs_re_le_norm _).trans (bound.1 s)
    · simp only [eqF,real_part_marks (cf _)]
      exact Complex.continuous_re.continuousAt.tendsto.comp (lim n e)
  have intF (s : Finset TorusMode) (e : ℝ) : Integrable (F s e) μ := by
    have hh (j : Fin 4) : Measurable (fun y => h y j) :=
      measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
    have meas := Complex.continuous_re.measurable.comp (sample_weight_measurable s m w g hh (prepared_phase_measurable e Z hZ))
    exact (bi 0).mono' meas.aestronglyMeasurable (path.mono fun y hy => (hy.2.2 0 e).2.1 s)
  have full := averaged_real_orders W (fun e => (base e).2.1) (path.mono fun y hy => hy.1)
    (fun n => ⟨B n,bi n,path.mono fun y hy e => (hy.2.2 n e).1⟩)
  have cuts (s) := averaged_real_orders (F s) (intF s) (path.mono fun y hy => hy.2.1 s)
    (fun n => ⟨B n,bi n,path.mono fun y hy e => (hy.2.2 n e).2.1 s⟩)
  refine ⟨ν,Z,W,prob,field,hZ,@marg,fun e => ⟨(base e).1,(base e).2.1,(base e).2.2.1,
    fun y => Complex.continuous_re.continuousAt.tendsto.comp ((base e).2.2.2.1 y)⟩,full.1,fun s => (cuts s).1,?_⟩
  intro n e
  refine ⟨(full.2 n e).1,(full.2 n e).2,?_⟩
  rw [(full.2 n e).2]
  have lim := tendsto_integral_filter_of_dominated_convergence (B n)
    (.of_forall fun s => (((cuts s).2 n e).1).aestronglyMeasurable)
    (.of_forall fun s => path.mono fun y hy => (hy.2.2 n e).2.1 s) (bi n)
    (path.mono fun y hy => (hy.2.2 n e).2.2)
  exact lim.congr fun s => ((cuts s).2 n e).2.symm


/-- At g=1 each derivative at zero of the positive, cutoff-independent
vacuum partition equals the integral of the explicit finite product-of-cycles
formula with the free determinant retained. -/
theorem inverse_prepared_vacuum_coefficients {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ]
    (inverse : ∀ s : ℝ, 0≤s → Integrable (fun y : WilsonGeometry => (y.1:ℝ)^(-s)) ρ) :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ)
      (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2)) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ρ.prod ν
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,0<P e ∧ ∀ y,Tendsto (fun s => (sampleWeight s m w 1 (fun j => (y.1.2 j:ℝ)) (preparedPhase e Z y)).re)
          atTop (𝓝 (W e y))) ∧ ContDiff ℝ (⊤:ℕ∞) P ∧
      ∀ n,Integrable (preparedElectricOrder hm hw hZ n) μ ∧
        iteratedDeriv n P 0=∫ y,preparedElectricOrder hm hw hZ n y ∂μ := by
  obtain ⟨ν,Z,W,prob,field,hZ,marg,base,sm,_,D⟩ := inverse_prepared_smooth_partition hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ ρ inverse
  letI : IsProbabilityMeasure ν := prob
  let μ := ρ.prod ν
  refine ⟨ν,Z,hZ,W,prob,field,@marg,fun e => ⟨(base e).2.2.1,(base e).2.2.2⟩,sm,?_⟩
  intro n
  have eq : (fun y => iteratedDeriv n (fun e => W e y) 0) =ᵐ[μ] preparedElectricOrder hm hw hZ n := by
    filter_upwards [(inverse_prepared_spatial_moments ρ inverse hZ (fun t => marg t)).2] with y mom
    let h := fun j => (y.1.2 j:ℝ)
    let X := preparedInterval Z y
    let mx (j b) : Measurable (X j b) :=
      (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
    let weight := chargeWeight m w 1 h mx mom
    have eqW : (fun e => W e y)=fun e => (weight e).re := by
      funext e
      apply tendsto_nhds_unique ((base e).2.2.2 y)
      have lim := Complex.continuous_re.continuousAt.tendsto.comp (sample_weight_hs_limit m w 1 h mx mom e)
      exact lim.congr fun s => congrArg (fun f => (sampleWeight s m w 1 h f).re)
        (funext fun j => funext fun b => funext fun x => (prepared_phase_readout ..).symm)
    change iteratedDeriv n (fun e => W e y) 0 = _
    rw [eqW,real_part_marks (all_sample_charge_orders m w 1 h mx mom).1]
    have rev (j x) : X j false x= -X j true (x-wilsonAxisDisplacement j (h j)) := by simp [X,h,preparedInterval,preparedSlot]
    have id := physical_electric_weight_orders hm hw h (fun j => (y.1.2 j).2.1) mx mom rev n
    unfold preparedElectricOrder
    rw [dif_pos mom]
    exact congrArg Complex.re id
  exact ⟨(D n 0).1.congr eq,(D n 0).2.1.trans (integral_congr_ae eq)⟩

end UV.WilsonCharge

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Prepared Wilson source audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.WilsonCharge.inverse_prepared_smooth_partition,
    `UV.WilsonCharge.inverse_prepared_vacuum_coefficients]
  for name in roots do
    unless env.contains name do throwError "Missing prepared Wilson source root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved prepared Wilson source axiom {dependency}"
  Lean.logInfo m!"Prepared Wilson source roots passed: {roots.size}"
  Lean.logInfo m!"Prepared Wilson source namespace audit passed: {names.length}"
  Lean.logInfo m!"Prepared Wilson source transitive axioms: {state.axioms.toList}"
