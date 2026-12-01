import UV.WilsonChargeElectricPartition

/-! The positive compact vacuum and its order-by-order relative determinant
coefficients under the same prepared Gaussian and geometry integrals. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology
private abbrev M := normalizedTorusVolume

/-- For the prepared sample, extend the coefficient by zero off the full-measure
set on which all interval marks have finite moments. -/
def preparedElectricOrder {m w : ℝ} (hm : 0<m) (hw : 0≤w)
    {Z : IntervalSlot→PhotonSample→ℝ} (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (n : ℕ) (y : PreparedSample) : ℝ := by
  classical
  let h := fun j => (y.1.2 j:ℝ)
  let X := preparedInterval Z y
  let mx (j b) : Measurable (X j b) := (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  exact if mom : ∀ j b (k : ℕ),MemLp (fun x => |X j b x|^k) 2 M then
    ((wilsonZeroPhotonWeight m w h:ℂ)* ∑ c : OrderedFinpartition n,
      ∏ j,connectedElectricJet hm hw h (fun i => (y.1.2 i).2.1) mx mom (c.partSize j)).re else 0

/-- At g=1 each derivative at zero of the positive, cutoff-independent
vacuum partition equals the integral of the explicit finite product-of-cycles
formula with the free determinant retained. -/
theorem prepared_vacuum_electric_coefficients {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ)
      (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2)) (W : ℝ→PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,0<P e ∧ ∀ y,Tendsto (fun s => (sampleWeight s m w 1 (fun j => (y.1.2 j:ℝ)) (preparedPhase e Z y)).re)
          atTop (𝓝 (W e y))) ∧ ContDiff ℝ (⊤:ℕ∞) P ∧
      ∀ n,Integrable (preparedElectricOrder hm hw hZ n) μ ∧
        iteratedDeriv n P 0=∫ y,preparedElectricOrder hm hw hZ n y ∂μ := by
  obtain ⟨ν,Z,W,prob,field,hZ,marg,base,sm,_,D⟩ := marked_field_smooth_partition hd hm hw (g:=1) ⟨zero_le_one,le_rfl⟩ η
  letI : IsProbabilityMeasure ν := prob
  let μ := ((normalizedReturn d).prod η).prod ν
  refine ⟨ν,Z,hZ,W,prob,field,@marg,fun e => ⟨(base e).2.2.1,(base e).2.2.2⟩,sm,?_⟩
  intro n
  have eq : (fun y => iteratedDeriv n (fun e => W e y) 0) =ᵐ[μ] preparedElectricOrder hm hw hZ n := by
    filter_upwards [(prepared_spatial_moments hd η hZ (fun t => marg t)).2] with y mom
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
