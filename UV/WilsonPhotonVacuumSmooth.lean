import UV.WilsonChargeVacuumOrders
import UV.WilsonPhotonPartitionResponse

/-! Smoothness in real electric charge of the full compact vacuum after
the shared geometry and Gaussian have been integrated. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Matrix Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal
private abbrev M := normalizedTorusVolume

private theorem real_part_marks {F : ℝ→ℂ} (hf : ContDiff ℝ (⊤:ℕ∞) F) (n : ℕ) :
    iteratedDeriv n (fun v => (F v).re)=fun v => (iteratedDeriv n F v).re := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [iteratedDeriv_succ,ih]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v
      ((hf.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n)) v).hasDerivAt).deriv

/-- For every finite real charge order, differentiating the positive
partition commutes with both integration and removal of the charged
Fourier cutoff. No summation over charge orders is used. -/
theorem marked_field_smooth_partition {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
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
  obtain ⟨ν,Z,W,prob,field,hZ,marg,base,_,_⟩ := marked_field_partition_response hd hm hw hg η
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let μ := ((normalizedReturn d).prod η).prod ν
  let h (y : PreparedSample) j := (y.1.2 j:ℝ)
  let F := fun s e y => (sampleWeight s m w g (h y) (preparedPhase e Z y)).re
  let X := preparedInterval Z
  have mx (y : PreparedSample) (j b) : Measurable (X y j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  have ⟨joint,good⟩ := prepared_spatial_moments hd η hZ (fun t => marg t)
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

theorem marked_smooth_partition {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := fun s e y => (sampleWeight s m w g (h y) (preparedPhase e Z y)).re
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,Measurable (W e) ∧ Integrable (W e) μ ∧ 0<P e ∧
        ∀ y,Tendsto (fun s => F s e y) atTop (𝓝 (W e y))) ∧
      ContDiff ℝ (⊤:ℕ∞) P ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
        iteratedDeriv n P e=∫ y,iteratedDeriv n (fun v => W v y) e ∂μ ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ y,F s v y ∂μ) e) atTop (𝓝 (iteratedDeriv n P e)) := by
  obtain ⟨ν,Z,W,prob,_,hz,marg,base,sm,_,lim⟩ := marked_field_smooth_partition hd hm hw hg η
  exact ⟨ν,Z,W,prob,hz,@marg,base,sm,lim⟩

end UV.WilsonCharge
