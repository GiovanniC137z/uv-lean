import UV.CompletionWilsonSoftRadiusFiniteSourceWick

/-! Derivatives of the same finite and full physical source averages.

The existing polynomial response majorants also justify extracting
every fixed electric derivative from each literal finite source
expectation. The joint law is written with geometry first and the
two correlated readouts second, matching the positional Wick
identity. A centered boundary product has the required square
integrability under precisely this law.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ENNReal RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

theorem soft_weighted_single_average_orders {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (V : ℝ → Ω → ℂ)
    (meas : ∀ e, AEStronglyMeasurable (V e) μ)
    (B : ℕ → Ω → ℝ) (mem : ∀ n, MemLp (B n) 2 μ)
    (smooth : ∀ᵐ y ∂μ, ContDiff ℝ (⊤ : ℕ∞) (fun e => V e y))
    (bound : ∀ᵐ y ∂μ, ∀ n e, ‖iteratedDeriv n (fun v => V v y) e‖ ≤ B n y)
    (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * V e y ∂μ) ∧
      ∀ (n : ℕ) (e : ℝ), Integrable (fun y => f y * iteratedDeriv n (fun v => V v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y, f y * V v y ∂μ) e =
          ∫ y, f y * iteratedDeriv n (fun v => V v y) e ∂μ := by
  have paths : ∀ᵐ y ∂μ, ContDiff ℝ (⊤ : ℕ∞) (fun v => V v y) ∧
      (∀ _ : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun v => V v y)) ∧ ∀ n e,
      (∀ _ : ℕ, ‖iteratedDeriv n (fun v => V v y) e‖ ≤ B n y) ∧
      ‖iteratedDeriv n (fun v => V v y) e‖ ≤ B n y ∧
      Tendsto (fun _ : ℕ => iteratedDeriv n (fun v => V v y) e) atTop
        (𝓝 (iteratedDeriv n (fun v => V v y) e)) := by
    filter_upwards [smooth, bound] with y hy hb
    exact ⟨hy, fun _ => hy, fun n e => ⟨fun _ => hb n e, hb n e, tendsto_const_nhds⟩⟩
  have result := averaged_probe_orders (atTop : Filter ℕ) V (fun _ => V)
    (fun _ e => meas e) B mem paths f hf
  exact ⟨result.1, fun n e => ⟨(result.2.2 n e).1, (result.2.2 n e).2.1⟩⟩

theorem soft_radius_finite_average_orders {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : ℝ} (hR : 1 ≤ R)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w) (h : Ω → Fin 4 → ℝ)
    (mh : ∀ j, Measurable (fun y => h y j))
    (hh : ∀ y j, h y j ∈ Icc (1 : ℝ) 2)
    {X : Ω → Fin 4 → Bool → Torus → ℝ}
    (mX : ∀ j b, Measurable (fun q : Ω × Torus => X q.1 j b q.2))
    (joint : ∀ j b (n : ℕ),
      MemLp (fun q : Ω × Torus => |X q.1 j b q.2| ^ n) 2 (μ.prod Mtorus))
    (s : Finset TorusMode) (f : Ω → ℂ) (hf : MemLp f 2 μ) :
    let V := fun e y => softRadiusSampleWeight s R M w (h y)
      (fun j b x => phaseMark 0 e (X y j b x))
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * V e y ∂μ) ∧
      ∀ (n : ℕ) (e : ℝ), Integrable (fun y => f y * iteratedDeriv n (fun v => V v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y, f y * V v y ∂μ) e =
          ∫ y, f y * iteratedDeriv n (fun v => V v y) e ∂μ := by
  intro V
  have good := soft_radius_spatial_good_ae mX joint
  obtain ⟨C, hC, bound⟩ := soft_radius_sample_response_bounds hR M hw
  let B := fun n y => responseMajorant C (X y) n
  have mem (n) : MemLp (B n) 2 μ := majorant_mem_two joint hC n
  have meas (e : ℝ) : AEStronglyMeasurable (V e) μ := by
    apply Measurable.aestronglyMeasurable
    apply soft_radius_sample_weight_measurable s R M w mh
    intro j b
    simp only [phaseMark, pow_zero, one_mul]
    change Measurable (fun q : Ω × Torus =>
      Complex.exp ((e : ℂ) * (-Complex.I * (X q.1 j b q.2 : ℂ))))
    exact Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (mX j b)).const_mul (-Complex.I)).const_mul (e : ℂ))
  have smooth : ∀ᵐ y ∂μ, ContDiff ℝ (⊤ : ℕ∞) (fun e => V e y) := by
    filter_upwards [good] with y my
    let mx : ∀ j b, Measurable (X y j b) := fun j b => (mX j b).comp (measurable_const.prodMk measurable_id)
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun e => softRadiusSampleWeight s R M w (h y) (fun j b x => phaseMark 0 e (X y j b x)))
    rw [soft_radius_sample_curve_cut hR M w (h y) mx my s]
    exact ((cut_regular _).restrict_scalars ℝ).comp
      (soft_radius_source_smooth hR M w (h y) mx my).1
  have bounded : ∀ᵐ y ∂μ, ∀ n e, ‖iteratedDeriv n (fun v => V v y) e‖ ≤ B n y := by
    filter_upwards [good] with y my
    intro n e
    let mx : ∀ j b, Measurable (X y j b) := fun j b => (mX j b).comp (measurable_const.prodMk measurable_id)
    exact (bound (h y) (hh y) mx my n e).1 s
  exact soft_weighted_single_average_orders V meas B mem smooth bounded f hf

abbrev SoftRadiusGeometrySample := WilsonGeometry × PhotonSample × PhotonSample

def softRadiusJointWeight {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (e : ℝ) (t : SoftRadiusGeometrySample) : ℂ :=
  softRadiusPreparedWeight hR M w hZ e (t.1, t.2.1)

def softRadiusJointCutWeight (s : Finset TorusMode) (R M w : ℝ)
    (Z : IntervalSlot → PhotonSample → ℝ) (e : ℝ) (t : SoftRadiusGeometrySample) : ℂ :=
  softRadiusSampleWeight s R M w (fun b => (t.1.2 b : ℝ))
    (fun j b x => phaseMark 0 e (softRadiusJointReadout R Z t.1 t.2 (.inl (j, b, x))))

theorem soft_radius_geometry_interval_measurable (R : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (j : Fin 4) (b : Bool) :
    Measurable (fun q : SoftRadiusGeometrySample × Torus =>
      softRadiusJointReadout R Z q.1.1 q.1.2 (.inl (j, b, q.2))) :=
  (soft_radius_prepared_interval_measurable R hZ j b).comp
    ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd)

theorem soft_radius_geometry_spatial_moments {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    let ρ := (normalizedReturn d).prod η
    ∀ j b (n : ℕ), MemLp (fun q : SoftRadiusGeometrySample × Torus =>
      |softRadiusJointReadout R Z q.1.1 q.1.2 (.inl (j, b, q.2))| ^ n) 2
        ((ρ.prod (ν.prod ν)).prod Mtorus) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ j b n
  have pres := ((MeasurePreserving.id ρ).prod (measurePreserving_fst (μ := ν) (ν := ν))).prod
    (MeasurePreserving.id Mtorus)
  have m := (soft_radius_prepared_spatial_moments hR hd η field hZ).1 j b n
  exact m.comp_measurePreserving (f := fun z : SoftRadiusGeometrySample × Torus => ((z.1.1, z.1.2.1), z.2)) pres

theorem soft_radius_centered_boundary_mem_two {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (a b : FourierBoundaryPort) :
    MemLp (fun t : SoftRadiusGeometrySample =>
      (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ)) 2
        (((normalizedReturn d).prod η).prod (ν.prod ν)) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  let oldZ := fun (t : IntervalSlot) (z : PhotonSample) => z (photonFeature t)
  have oldField : IsIntervalField ν oldZ := ⟨field.1, fun _ => Filter.EventuallyEq.rfl⟩
  let q : Fin 2 → ℝ := ![softRadiusEnergy R a.1, softRadiusEnergy R b.1]
  let v : Fin 2 → PhotonHilbert := ![softRadiusBoundaryTest R a.1 a.2.1 a.2.2,
    softRadiusBoundaryTest R b.1 b.2.1 b.2.2]
  have positive (i : Fin 2) : 0 < q i := by
    fin_cases i <;> simp only [q]
    · exact div_pos (mode_energy_pos a.1.2) (sq_pos_of_pos (zero_lt_one.trans_le hR))
    · exact div_pos (mode_energy_pos b.1.2) (sq_pos_of_pos (zero_lt_one.trans_le hR))
  have mom := ((boundary_word_moments oldField ρ q positive v).1).comp_measurePreserving
    (measurePreserving_prodAssoc ρ ν ν).symm
  let K := inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
    (softRadiusBoundaryTest R b.1 b.2.1 b.2.2)
  apply ((mom.sub (memLp_const K)).ofReal).ae_eq
  apply Filter.Eventually.of_forall
  intro t
  change (((boundaryWord q v ((t.1, t.2.1), t.2.2) - K : ℝ) : ℂ)) = _
  simp [q, v, boundaryWord, Fin.prod_univ_succ, softRadiusCenteredBoundary,
    softRadiusJointReadout, soft_radius_joint_boundary_covariance, K]

/-- Both expectation differentiation and the actual carrier limit
are available on the exact geometry/two-copy law of the Wick
identity, for any square-integrable observable of that sample. -/
theorem soft_radius_joint_observable_orders {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (f : SoftRadiusGeometrySample → ℂ)
    (hf : MemLp f 2 (((normalizedReturn d).prod η).prod (ν.prod ν))) :
    let μ := ((normalizedReturn d).prod η).prod (ν.prod ν)
    let N := softRadiusJointWeight hR M w hZ
    let cut := fun s => softRadiusJointCutWeight s R M w Z
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ y, f y * N e y ∂μ) ∧
      (∀ s (n : ℕ) (e : ℝ),
        Integrable (fun y => f y * iteratedDeriv n (fun v => cut s v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y, f y * cut s v y ∂μ) e =
          ∫ y, f y * iteratedDeriv n (fun v => cut s v y) e ∂μ) ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun y => f y * iteratedDeriv n (fun v => N v y) e) μ ∧
        iteratedDeriv n (fun v => ∫ y, f y * N v y ∂μ) e =
          ∫ y, f y * iteratedDeriv n (fun v => N v y) e ∂μ ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ y, f y * cut s v y ∂μ) e)
          atTop (𝓝 (iteratedDeriv n (fun v => ∫ y, f y * N v y ∂μ) e)) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro μ N cut
  let h := fun t : SoftRadiusGeometrySample => fun j => (t.1.2 j : ℝ)
  have mh (j) : Measurable (fun t : SoftRadiusGeometrySample => h t j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have hh (t) (j) : h t j ∈ Icc (1 : ℝ) 2 := (t.1.2 j).2
  let mX := soft_radius_geometry_interval_measurable R hZ
  have joint := soft_radius_geometry_spatial_moments hR hd η field hZ
  have full := soft_radius_averaged_sample_orders (μ := μ)
    (X := fun (t : SoftRadiusGeometrySample) j b x => softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x))) hR M hw h mh hh mX joint f hf
  have source : softRadiusRandomWeight (X := fun (t : SoftRadiusGeometrySample) j b x => softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x))) hR M w h mX = N := rfl
  rw [source] at full
  refine ⟨full.1, fun s n e => ?_, full.2.2⟩
  exact (soft_radius_finite_average_orders (μ := μ)
    (X := fun (t : SoftRadiusGeometrySample) j b x => softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x))) hR M hw h mh hh mX joint s f hf).2 n e

end UV.WilsonSoft
