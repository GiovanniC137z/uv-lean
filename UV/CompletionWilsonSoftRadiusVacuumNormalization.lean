import UV.CompletionWilsonSoftRadiusCenteredJets

/-! The actual vacuum normalization and its second-order calculus.

The denominator is the full source averaged on the same geometry
and two-copy photon law. At zero electric charge it is identified
with the previously constructed positive history partition. The
calculus lemmas retain the zero and first centered jets, so the
second quotient derivative has precisely that vacuum denominator.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_real_second_differentiable {f : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have smooth : ContDiffAt ℝ 1 (fun t => fderiv ℝ f t (1 : ℝ)) x :=
    (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply contDiffAt_const
  simpa only [fderiv_deriv] using smooth.differentiableAt (by norm_num)

theorem soft_real_product_second {f g : ℝ → ℂ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun x => f x * g x) 0 =
      iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 := by
  have first : deriv (fun x => f x * g x) =ᶠ[𝓝 (0 : ℝ)]
      (fun x => deriv f x * g x + f x * deriv g x) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with x hx hy
    exact ((hx.differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hy.differentiableAt (by norm_num)).hasDerivAt).deriv
  have df := (hf.differentiableAt (by norm_num)).hasDerivAt
  have dg := (hg.differentiableAt (by norm_num)).hasDerivAt
  have ddf := (soft_real_second_differentiable hf).hasDerivAt
  have ddg := (soft_real_second_differentiable hg).hasDerivAt
  have second := ((ddf.fun_mul dg).add (df.fun_mul ddg)).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [first.deriv_eq]
  exact second.trans (by ring)

theorem soft_real_centered_quotient_second {N P : ℝ → ℂ}
    (hN : ContDiffAt ℝ 2 N 0) (hP : ContDiffAt ℝ 2 P 0)
    (hn : P 0 ≠ 0) (zero : N 0 = 0) (first : deriv N 0 = 0) :
    deriv (fun e => N e / P e) 0 = 0 ∧
      iteratedDeriv 2 (fun e => N e / P e) 0 = iteratedDeriv 2 N 0 / P 0 := by
  let I := fun e => (P e)⁻¹
  have hI : ContDiffAt ℝ 2 I 0 := hP.inv hn
  constructor
  · have product := ((hN.differentiableAt (by norm_num)).hasDerivAt.fun_mul
      (hI.differentiableAt (by norm_num)).hasDerivAt).deriv
    simpa only [div_eq_mul_inv, I, zero, first, zero_mul, add_zero] using product
  · simpa only [div_eq_mul_inv, I, zero, first, zero_mul, mul_zero, add_zero] using
      soft_real_product_second hN hI

theorem soft_real_inverse_second {C : ℝ → ℂ}
    (hC : ContDiffAt ℝ 2 C 0) (hn : C 0 ≠ 0) (first : deriv C 0 = 0) :
    iteratedDeriv 2 (fun e => (C e)⁻¹) 0 = -iteratedDeriv 2 C 0 / C 0 ^ 2 := by
  let I := fun e => (C e)⁻¹
  have hI : ContDiffAt ℝ 2 I 0 := hC.inv hn
  have near : ∀ᶠ e in 𝓝 (0 : ℝ), C e ≠ 0 := hC.continuousAt.eventually_ne hn
  have identity : (fun e => C e * I e) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℂ)) :=
    near.mono fun e he => mul_inv_cancel₀ he
  have equation := identity.iteratedDeriv_eq 2
  rw [soft_real_product_second hC hI] at equation
  have constant : iteratedDeriv 2 (fun _ : ℝ => (1 : ℂ)) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    simp [deriv_const']
  rw [constant] at equation
  simp only [first, zero_mul, mul_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_zero] at equation
  change deriv (deriv C) 0 * (C 0)⁻¹ + C 0 * deriv (deriv I) 0 = 0 at equation
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv I) 0 = -deriv (deriv C) 0 / C 0 ^ 2
  field_simp [hn] at equation ⊢
  linear_combination equation

def softRadiusHistoryLaw (η : Measure (Fin 4 → HopLength)) : Measure SoftHistory :=
  η.map (fun h j => (h j : ℝ))

theorem soft_radius_history_coercion_measurable :
    Measurable (fun h : Fin 4 → HopLength => fun j => (h j : ℝ)) :=
  measurable_pi_lambda _ fun j => measurable_subtype_coe.comp (measurable_pi_apply j)

theorem soft_radius_history_probability (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (softRadiusHistoryLaw η) :=
  Measure.isProbabilityMeasure_map soft_radius_history_coercion_measurable.aemeasurable

theorem soft_radius_history_support (η : Measure (Fin 4 → HopLength)) :
    ∀ᵐ h ∂softRadiusHistoryLaw η, ∀ j, h j ∈ Icc (1 : ℝ) 2 := by
  have measurable : MeasurableSet {h : SoftHistory | ∀ j, h j ∈ Icc (1 : ℝ) 2} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)
  apply (ae_map_iff soft_radius_history_coercion_measurable.aemeasurable measurable).mpr
  exact .of_forall fun h j => (h j).2

def softRadiusVacuumPartition {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ) (e : ℝ) : ℂ :=
  ∫ t : SoftRadiusGeometrySample, softRadiusJointWeight hR M w hZ e t
    ∂((normalizedReturn d).prod η).prod (ν.prod ν)

theorem soft_radius_joint_weight_zero_ae {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M w : ℝ) (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (probe : Fin 4) (p : TorusMode) :
    (fun t : SoftRadiusGeometrySample => softRadiusJointWeight hR M w hZ 0 t) =ᵐ[
      ((normalizedReturn d).prod η).prod (ν.prod ν)]
      (fun t => softNonlinearWeight hR M w 1 (fun j => (t.1.2 j : ℝ)) probe p (0, 0)) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let h := fun t : SoftRadiusGeometrySample => fun j => (t.1.2 j : ℝ)
  let mX := soft_radius_geometry_interval_measurable R hZ
  have good := soft_radius_spatial_good_ae (X := fun (t : SoftRadiusGeometrySample) j b x =>
    softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x))) (μ := ((normalizedReturn d).prod η).prod (ν.prod ν)) mX (soft_radius_geometry_spatial_moments hR hd η field hZ)
  filter_upwards [good] with t ht
  have source := congrFun (soft_radius_random_weight_on_good (X := fun (t : SoftRadiusGeometrySample) j b x =>
    softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x))) hR M w h mX t ht) 0
  change softRadiusJointWeight hR M w hZ 0 t =
    restoredHS (softRestoredSource hR M w 1 (h t) probe p (0, 0))
  rw [show softRadiusJointWeight hR M w hZ 0 t =
      softRadiusMeasuredWeight hR M w (h t)
        (fun j b => (mX j b).comp (measurable_const.prodMk measurable_id)) ht 0 from source]
  rw [softRadiusMeasuredWeight, soft_radius_measured_zero hR M w 1 (h t) probe p]

theorem soft_radius_vacuum_zero_history {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M w : ℝ) (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (probe : Fin 4) (p : TorusMode) :
    softRadiusVacuumPartition hR M w hZ η ν d 0 =
      softHistoryPartition hR M w 1 probe p (softRadiusHistoryLaw η) (0, 0) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let W := fun h : Fin 4 → HopLength => softNonlinearWeight hR M w 1 (fun j => (h j : ℝ)) probe p (0, 0)
  rw [softRadiusVacuumPartition,
    integral_congr_ae (soft_radius_joint_weight_zero_ae hR hd M w η field hZ probe p)]
  rw [integral_fun_fst (μ := (normalizedReturn d).prod η) (ν := ν.prod ν)
      (fun v : VisitDepth × (Fin 4 → HopLength) => W v.2),
    integral_fun_snd (μ := normalizedReturn d) (ν := η) W]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [softHistoryPartition, softRadiusHistoryLaw, integral_map
    soft_radius_history_coercion_measurable.aemeasurable
    (soft_weight_history_measurable hR M w 1 probe p (0, 0)).aestronglyMeasurable]

theorem soft_radius_vacuum_zero_positive {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    (softRadiusVacuumPartition hR M w hZ η ν d 0).im = 0 ∧
      0 < (softRadiusVacuumPartition hR M w hZ η ν d 0).re := by
  letI := soft_radius_history_probability η
  rw [soft_radius_vacuum_zero_history hR hd M w η field hZ 0 0]
  exact soft_history_zero_partition_positive hR hw hM 1 0 0
    (softRadiusHistoryLaw η) (soft_radius_history_support η)

theorem soft_radius_vacuum_smooth {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (softRadiusVacuumPartition hR M w hZ η ν d) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  simpa only [one_mul, softRadiusVacuumPartition] using
    (soft_radius_joint_observable_orders hR hd M hw η field hZ (fun _ => (1 : ℂ)) (memLp_const 1)).1

/-- Division is by the actual source vacuum partition. The proved
zero/first centered jets eliminate all denominator-derivative terms
at second order; no zero-jet assumption is made here. -/
theorem soft_radius_normalized_centered_second {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) :
    let N := softRadiusCenteredPartition hR M w hZ η ν d a b
    let P := softRadiusVacuumPartition hR M w hZ η ν d
    deriv (fun e => N e / P e) 0 = 0 ∧
      iteratedDeriv 2 (fun e => N e / P e) 0 = iteratedDeriv 2 N 0 / P 0 := by
  intro N P
  have smoothN := (soft_radius_joint_observable_orders hR hd M hw η field hZ
    (fun t => (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ))
    (soft_radius_centered_boundary_mem_two hR hd η field a b)).1
  have smoothP := soft_radius_vacuum_smooth hR hd M hw η field hZ
  have nonzero : P 0 ≠ 0 := by
    intro he
    have hp := (soft_radius_vacuum_zero_positive hR hd hw hM η field hZ).2
    change 0 < (P 0).re at hp
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have jets := soft_radius_centered_zero_first hR hd M hw η field hZ a b
  exact soft_real_centered_quotient_second (contDiff_infty.mp smoothN 2).contDiffAt
    (contDiff_infty.mp smoothP 2).contDiffAt nonzero jets.1 jets.2

end UV.WilsonSoft
