import UV.WilsonChargeWeightBudget
import UV.WilsonChargeAveragedDerivatives

/-! Differentiation of the positive charged finite-volume partition after
removing its charged Fourier cutoff and preparing its common return. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Matrix Real Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ComplexConjugate ENNReal
private abbrev M := normalizedTorusVolume

/-- The Gaussian expectation of the sample charge response is the
derivative of the positive partition at every real charge. The same
samples give the pointwise limit of the differentiated Fourier sections.
The kernel and the restored first trace use the same oriented intervals. -/
theorem marked_field_partition_response {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := fun s e y => sampleWeight s m w g (h y) (preparedPhase e Z y)
      (∀ e,Measurable (W e) ∧ Integrable (W e) μ ∧ 0<∫ y,W e y ∂μ ∧
        (∀ y,Tendsto (fun s => F s e y) atTop (𝓝 (W e y:ℂ))) ∧
        Tendsto (fun s => ∫ y,(F s e y).re ∂μ) atTop (𝓝 (∫ y,W e y ∂μ))) ∧
      (∀ᵐ y ∂μ,∀ e, DifferentiableAt ℝ (fun v => W v y) e ∧
        Tendsto (fun s => deriv (fun v => F s v y) e) atTop (𝓝 (Complex.ofReal (deriv (fun v => W v y) e)))) ∧
      ∀ e,Integrable (fun y => deriv (fun v => W v y) e) μ ∧
        HasDerivAt (fun v => ∫ y,W v y ∂μ) (∫ y,deriv (fun v => W v y) e ∂μ) e := by
  obtain ⟨ν,Z,prob,field,hZ,marg⟩ := physical_interval_field
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let μ := ((normalizedReturn d).prod η).prod ν
  let h (y : PreparedSample) j := (y.1.2 j:ℝ)
  let F := fun s e y => sampleWeight s m w g (h y) (preparedPhase e Z y)
  have hlen (j : Fin 4) : Measurable (fun y => h y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have prep (e : ℝ) := measured_partition hm hw hg μ h hlen (fun y j => (y.1.2 j).2)
    (preparedPhase e Z) (prepared_phase_measurable e Z hZ) (fun _ _ _ => by simp [preparedPhase,phase_mark_norm])
    (fun _ _ _ => (phase_mark_zero_conj ..).symm)
  choose W cutW measW intW bounds lower upper posW intCut using prep
  refine ⟨ν,Z,W,prob,field,hZ,@marg,fun e => ⟨measW e,intW e,posW e,cutW e,intCut e⟩,?_⟩
  let X := preparedInterval Z
  have mx (y : PreparedSample) (j b) : Measurable (X y j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  have ⟨joint,good⟩ := prepared_spatial_moments hd η hZ (fun t => marg t)
  obtain ⟨C,_,response⟩ := uniform_weight_derivative m w g
  have localResult : ∀ᵐ y ∂μ, ∀ e, DifferentiableAt ℝ (fun v => W v y) e ∧
      Tendsto (fun s => deriv (fun v => F s v y) e) atTop (𝓝 (Complex.ofReal (deriv (fun v => W v y) e))) ∧
      ‖deriv (fun v => W v y) e‖≤C*intervalSize (X y) := by
    filter_upwards [good] with y my
    let weight := chargeWeight m w g (h y) (mx y) my
    have eqF (s : Finset TorusMode) (v : ℝ) :
        F s v y = sampleWeight s m w g (h y) (fun j b x => phaseMark 0 v (X y j b x)) :=
      congrArg (sampleWeight s m w g (h y)) (funext fun j => funext fun b => funext fun x => prepared_phase_readout ..)
    have eqW : (fun v => (W v y:ℂ))=weight := by
      funext v
      exact tendsto_nhds_unique (cutW v y) ((sample_weight_hs_limit m w g (h y) (mx y) my v).congr
        (fun s => (eqF s v).symm))
    have realW : (fun v => W v y)=(fun v => (weight v).re) := funext fun v => (congrArg Complex.re (congrFun eqW v))
    intro e
    have diff := sample_weight_derivative m w g (h y) (mx y) my e
    have dw : DifferentiableAt ℝ (fun v => W v y) e := by
      rw [realW]; exact Complex.reCLM.differentiableAt.comp e diff.differentiableAt
    have dc : Complex.ofReal (deriv (fun v => W v y) e)=deriv weight e := by
      exact (dw.hasDerivAt.ofReal_comp).deriv.symm.trans (congrArg (fun f => deriv f e) eqW)
    refine ⟨dw,?_,?_⟩
    · rw [dc]; simpa only [eqF] using sample_weight_derivative_limit m w g (h y) (mx y) my e
    · rw [←Complex.norm_real,dc]
      exact response (h y) (fun j => (y.1.2 j).2) (mx y) my e
  have df := localResult.mono fun y hy e => (hy e).1
  refine ⟨localResult.mono (fun y hy e => ⟨(hy e).1,(hy e).2.1⟩),?_⟩
  have intSlot (j : Fin 4) (b : Bool) : Integrable (fun y => slotSize (X y j b)) μ := by
    have sq : Integrable (fun p : PreparedSample×Torus => (X p.1 j b p.2)^2) (μ.prod M) := by
      simpa only [pow_one,sq_abs] using (joint j b 1).integrable_sq
    exact (integrable_const _).add sq.integral_prod_left
  have intAll : Integrable (fun y => C*intervalSize (X y)) μ :=
    (integrable_finset_sum Finset.univ (fun j _ => (intSlot j true).add (intSlot j false))).const_mul _
  intro e
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (by norm_num : (0:ℝ)<1)
    (.of_forall fun v => (measW v).aestronglyMeasurable) (intW e)
    (derivative_measurable (fun v => (measW v).aestronglyMeasurable) df e) (localResult.mono fun y hy v _ => (hy v).2.2)
    intAll (df.mono fun y hy v _ => (hy v).hasDerivAt)

theorem marked_partition_response {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := fun s e y => sampleWeight s m w g (h y) (preparedPhase e Z y)
      (∀ e,Measurable (W e) ∧ Integrable (W e) μ ∧ 0<∫ y,W e y ∂μ ∧
        (∀ y,Tendsto (fun s => F s e y) atTop (𝓝 (W e y:ℂ))) ∧
        Tendsto (fun s => ∫ y,(F s e y).re ∂μ) atTop (𝓝 (∫ y,W e y ∂μ))) ∧
      (∀ᵐ y ∂μ,∀ e, DifferentiableAt ℝ (fun v => W v y) e ∧
        Tendsto (fun s => deriv (fun v => F s v y) e) atTop (𝓝 (Complex.ofReal (deriv (fun v => W v y) e)))) ∧
      ∀ e,Integrable (fun y => deriv (fun v => W v y) e) μ ∧
        HasDerivAt (fun v => ∫ y,W v y ∂μ) (∫ y,deriv (fun v => W v y) e ∂μ) e := by
  obtain ⟨ν,Z,W,prob,_,hm,marg,rest⟩ := marked_field_partition_response hd hm hw hg η
  exact ⟨ν,Z,W,prob,hm,@marg,rest⟩

end UV.WilsonCharge
