import UV.CompletionWilsonSoftRadiusSourceLimit

/-! Zero and first jets of the actual centered boundary source.

The boundary covariance is subtracted before the charged source
is averaged. Its constant coefficient vanishes by the same two-port
Gaussian law. Its first electric coefficient is odd in that same
field and vanishes by the positional three-port Wick formula. The
finite determinant chain rule and the already proved expectation
limits transport these statements to the actual full source.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Slot := FourierSpinSlot
private abbrev Mtorus := normalizedTorusVolume

theorem soft_radius_centered_boundary_zero {R : ℝ} (hR : 1 ≤ R)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (g : WilsonGeometry) (a b : FourierBoundaryPort) :
    Integrable (softRadiusCenteredBoundary hR Z g a b) (ν.prod ν) ∧
      (∫ z, softRadiusCenteredBoundary hR Z g a b z ∂ν.prod ν) = 0 := by
  have lists : wilsonWickPartnerLists 2 = [[(0, 1)]] := by decide
  have pair := soft_radius_boundary_interval_wick hR field g ![.inr a, .inr b]
  simp [Fin.prod_univ_succ, lists, CurvatureWick.matchingWeight] at pair
  refine ⟨pair.1.sub (integrable_const _), ?_⟩
  rw [show softRadiusCenteredBoundary hR Z g a b = fun z =>
      softRadiusJointReadout R Z g z (.inr a) * softRadiusJointReadout R Z g z (.inr b) -
        softRadiusJointCovariance hR g (.inr a) (.inr b) by rfl,
    integral_sub pair.1 (integrable_const _), pair.2]
  simp

theorem soft_radius_prepared_centered_constant {S : Type} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (g : S → WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) (W : S → ℂ) (mW : Measurable W)
    {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    let F := fun t : S × PhotonSample × PhotonSample =>
      W t.1 * (softRadiusCenteredBoundary hR Z (g t.1) a b t.2 : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ (∫ t, F t ∂μ.prod (ν.prod ν)) = 0 := by
  intro F
  let ports : Fin 2 → PreparedPhotonPort S := ![.boundary a, .boundary b]
  have raw := (soft_radius_prepared_joint_port_wick hR hd g mg depth field hZ ports W mW cap).1
  have iw : Integrable (fun t : S × PhotonSample × PhotonSample => W t.1) (μ.prod (ν.prod ν)) :=
    Integrable.of_bound (mW.comp measurable_fst).aestronglyMeasurable C (.of_forall fun t => cap t.1)
  let K := inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
    (softRadiusBoundaryTest R b.1 b.2.1 b.2.2)
  have hi : Integrable F (μ.prod (ν.prod ν)) := by
    convert raw.sub (iw.const_mul (K : ℂ)) using 1
    funext t
    simp only [F, softRadiusCenteredBoundary, ports, PreparedPhotonPort.read,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      mul_one, soft_radius_joint_boundary_covariance, Pi.sub_apply, K]
    push_cast
    ring
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have point (s : S) : (∫ z, F (s, z) ∂ν.prod ν) = 0 := by
    rw [show (∫ z, F (s, z) ∂ν.prod ν) = W s *
      ((∫ z, softRadiusCenteredBoundary hR Z (g s) a b z ∂ν.prod ν : ℝ) : ℂ) by
        simp only [F, integral_const_mul, integral_complex_ofReal],
      (soft_radius_centered_boundary_zero hR field (g s) a b).2]
    simp
  simp only [point, integral_zero]

theorem soft_radius_prepared_centered_linear {S : Type} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (g : S → WilsonGeometry) (mg : Measurable g)
    (depth : MeasurePreserving (fun s => (g s).1) μ (normalizedReturn d))
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) (j : Fin 4) (c : Bool) (x : S → Torus) (mx : Measurable x)
    (W : S → ℂ) (mW : Measurable W) {C : ℝ} (cap : ∀ s, ‖W s‖ ≤ C) :
    let F := fun t : S × PhotonSample × PhotonSample => W t.1 *
      ((softRadiusCenteredBoundary hR Z (g t.1) a b t.2 *
        softRadiusJointReadout R Z (g t.1) t.2 (.inl (j, c, x t.1)) : ℝ) : ℂ)
    Integrable F (μ.prod (ν.prod ν)) ∧ (∫ t, F t ∂μ.prod (ν.prod ν)) = 0 := by
  intro F
  let u : PreparedPhotonPort S := .interval j c x mx
  let ports₃ : Fin 3 → PreparedPhotonPort S := ![.boundary a, .boundary b, u]
  let ports₁ : Fin 1 → PreparedPhotonPort S := ![u]
  have three := soft_radius_prepared_joint_port_wick hR hd g mg depth field hZ ports₃ W mW cap
  have one := soft_radius_prepared_joint_port_wick hR hd g mg depth field hZ ports₁ W mW cap
  have lists₃ : wilsonWickPartnerLists 3 = [] := by decide
  have lists₁ : wilsonWickPartnerLists 1 = [] := by decide
  simp only [lists₃, lists₁, List.map_nil, List.sum_nil, Complex.ofReal_zero, mul_zero, integral_zero] at three one
  let F₃ := fun t : S × PhotonSample × PhotonSample => W t.1 *
    ((∏ i, softRadiusJointReadout R Z (g t.1) t.2 ((ports₃ i).read t.1) : ℝ) : ℂ)
  let F₁ := fun t : S × PhotonSample × PhotonSample => W t.1 *
    ((∏ i, softRadiusJointReadout R Z (g t.1) t.2 ((ports₁ i).read t.1) : ℝ) : ℂ)
  let K := inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
    (softRadiusBoundaryTest R b.1 b.2.1 b.2.2)
  have eq : F = fun t => F₃ t - (K : ℂ) * F₁ t := by
    funext t
    simp only [F, F₃, F₁, ports₃, ports₁, u, PreparedPhotonPort.read,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      mul_one, softRadiusCenteredBoundary,
      soft_radius_joint_boundary_covariance, K]
    push_cast
    ring
  rw [eq]
  refine ⟨three.1.sub (one.1.const_mul (K : ℂ)), ?_⟩
  rw [integral_sub three.1 (one.1.const_mul (K : ℂ)), integral_const_mul, three.2, one.2]
  simp

theorem soft_radius_centered_coordinate_linear {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (s : Finset Slot) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) (i : SoftFiniteCoordinate s)
    (B : WilsonGeometry → ℂ) (mB : Measurable B)
    {C : ℝ} (hC : 0 ≤ C) (cap : ∀ g, ‖B g‖ ≤ C) :
    let ρ := (normalizedReturn d).prod η
    let F := fun t : SoftRadiusGeometrySample => B t.1 *
      ((softRadiusCenteredBoundary hR Z t.1 a b t.2 *
        softRadiusProjectedCoordinate s R M w Z t.1 t.2 1 i : ℝ) : ℂ)
    Integrable F (ρ.prod (ν.prod ν)) ∧ (∫ t, F t ∂ρ.prod (ν.prod ν)) = 0 := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ F
  let U := softRadiusCoordinateKernel s R M w i 1
  let F₀ := fun (l : SoftWilsonLink) (t : SoftRadiusGeometrySample) => B t.1 *
    ((softRadiusCenteredBoundary hR Z t.1 a b t.2 *
      softRadiusProjectedMark R Z t.1 t.2 l.1 l.2 1 (U l t.1) : ℝ) : ℂ)
  have per (l : SoftWilsonLink) :
      Integrable (F₀ l) (ρ.prod (ν.prod ν)) ∧ (∫ t, F₀ l t ∂ρ.prod (ν.prod ν)) = 0 := by
    obtain ⟨mu, Cu, hu, bu⟩ := soft_radius_coordinate_kernel_control hR s M hw i 1 l
    let W := fun q : WilsonGeometry × Torus => B q.1 * (U l q.1 q.2 : ℂ)
    have mW : Measurable W := (mB.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp mu)
    have bound (q : WilsonGeometry × Torus) : ‖W q‖ ≤ C * Cu := by
      simpa only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        mul_le_mul (cap q.1) (bu q.1 q.2) (norm_nonneg _) hC
    have depth : MeasurePreserving (fun q : WilsonGeometry × Torus => q.1.1)
        (ρ.prod Mtorus) (normalizedReturn d) := measurePreserving_fst.comp measurePreserving_fst
    have raw := soft_radius_prepared_centered_linear hR hd Prod.fst measurable_fst depth field hZ
      a b l.1 l.2 Prod.snd measurable_snd W mW bound
    let P := fun t : (WilsonGeometry × Torus) × PhotonSample × PhotonSample => W t.1 *
      ((softRadiusCenteredBoundary hR Z t.1.1 a b t.2 *
        softRadiusJointReadout R Z t.1.1 t.2 (.inl (l.1, l.2, t.1.2)) : ℝ) : ℂ)
    have shuffled := soft_spatial_integral_shuffle ρ (ν.prod ν) Mtorus P raw.1
    have point (t : SoftRadiusGeometrySample) : (∫ x, P ((t.1, x), t.2) ∂Mtorus) = F₀ l t := by
      have eq : (fun x => P ((t.1, x), t.2)) = fun x =>
          (B t.1 * (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ)) *
            ((U l t.1 x * softRadiusJointReadout R Z t.1 t.2 (.inl (l.1, l.2, x)) : ℝ) : ℂ) := by
        funext x
        dsimp only [P, W]
        push_cast
        ring
      rw [eq, integral_const_mul, integral_complex_ofReal]
      simp only [F₀, softRadiusProjectedMark, pow_one, Complex.ofReal_mul, mul_assoc]
    exact ⟨shuffled.1.congr (.of_forall point),
      (integral_congr_ae (.of_forall point)).symm.trans (shuffled.2.trans raw.2)⟩
  have expand : F = fun t => ∑ l, F₀ l t := by
    funext t
    simp only [F, F₀, softRadiusProjectedCoordinate, U, Complex.ofReal_mul, Complex.ofReal_sum,
      Finset.mul_sum]
  rw [expand]
  refine ⟨integrable_finset_sum _ (fun l _ => (per l).1), ?_⟩
  rw [integral_finset_sum _ (fun l _ => (per l).1)]
  simp only [(per _).2, Finset.sum_const_zero]

theorem soft_first_coordinate_chain (s : Finset Slot)
    (F : ℕ → ℝ → TraceKernel Slot)
    (hF : ∀ n t, HasDerivAt (F n) (F (n + 1) t) t) (t : ℝ) :
    deriv (restoredCut s ∘ F 0) t =
      ∑ i, softFiniteCoordinates s (F 1 t) i • softFiniteFirstCoefficient s (F 0 t) i := by
  classical
  let C := fun n e => softFiniteCoordinates s (F n e)
  have dC : HasDerivAt (C 0) (C 1 t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (softFiniteCoordinateMap s i).hasFDerivAt.comp_hasDerivAt t (hF 0 t)
  have eq : restoredCut s ∘ F 0 = softFiniteWeight s ∘ C 0 := by
    funext e
    exact (soft_finite_weight_coordinates s (F 0 e)).symm
  rw [eq]
  rw [(((soft_finite_weight_smooth s).differentiable (by decide) (C 0 t)).hasFDerivAt.comp_hasDerivAt t dC).deriv,
    soft_linear_coordinate_sum]
  rfl

theorem soft_radius_finite_centered_first {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (s : Finset TorusMode) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) :
    deriv (fun e => ∫ t : SoftRadiusGeometrySample,
      (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ) * softRadiusJointCutWeight s R M w Z e t
      ∂((normalizedReturn d).prod η).prod (ν.prod ν)) 0 = 0 := by
  classical
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  let μ := ρ.prod (ν.prod ν)
  let f := fun t : SoftRadiusGeometrySample => (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ)
  let B := fun (i : SoftFiniteCoordinate (spinBox s)) (g : WilsonGeometry) =>
    softFiniteFirstCoefficient (spinBox s) (softRadiusZeroSource hR M w (fun j => (g.2 j : ℝ))) i
  let F := fun i (t : SoftRadiusGeometrySample) => B i t.1 *
    ((softRadiusCenteredBoundary hR Z t.1 a b t.2 *
      softRadiusProjectedCoordinate (spinBox s) R M w Z t.1 t.2 1 i : ℝ) : ℂ)
  have mh : Measurable (fun g : WilsonGeometry => fun j => (g.2 j : ℝ)) :=
    measurable_pi_lambda _ fun j => measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
  have per (i : SoftFiniteCoordinate (spinBox s)) :
      Integrable (F i) μ ∧ (∫ t, F i t ∂μ) = 0 := by
    obtain ⟨mb, C, hC, cap⟩ := soft_radius_first_coefficient_control hR (spinBox s) M hw i
    exact soft_radius_centered_coordinate_linear hR hd (spinBox s) M hw η field hZ a b i
      (B i) (mb.comp mh) hC (fun g => cap _ (fun j => (g.2 j).2))
  have good := soft_radius_spatial_good_ae (μ := μ)
    (X := fun (t : SoftRadiusGeometrySample) j b x => softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x)))
    (soft_radius_geometry_interval_measurable R hZ)
    (soft_radius_geometry_spatial_moments hR hd η field hZ)
  have actual : (fun t : SoftRadiusGeometrySample => f t *
      deriv (fun e => softRadiusJointCutWeight s R M w Z e t) 0) =ᵐ[μ]
      (fun t => ∑ i, F i t) := by
    filter_upwards [good] with t ht
    let mx : ∀ j b, Measurable (fun x => softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x))) := fun j b => (soft_radius_geometry_interval_measurable R hZ j b).comp
      (measurable_const.prodMk measurable_id)
    have curve := soft_radius_sample_curve_cut hR M w (fun j => (t.1.2 j : ℝ)) mx ht s
    have chain := soft_first_coordinate_chain (spinBox s)
      (softRadiusMeasuredSource hR M w (fun j => (t.1.2 j : ℝ)) mx ht)
      (soft_radius_source_derivative hR M w (fun j => (t.1.2 j : ℝ)) mx ht) 0
    have zero := soft_radius_measured_zero hR M w 1 (fun j => (t.1.2 j : ℝ)) 0 0 mx ht
    change f t * deriv (fun e => softRadiusSampleWeight s R M w (fun j => (t.1.2 j : ℝ))
      (fun j b x => phaseMark 0 e (softRadiusJointReadout R Z t.1 t.2 (.inl (j, b, x))))) 0 = _
    rw [curve, chain]
    simp only [soft_radius_projected_coordinate_actual, zero, softRadiusZeroSource,
      f, F, B, Complex.real_smul, Complex.ofReal_mul, Finset.mul_sum,
      mul_assoc, mul_comm]
  have orders := soft_radius_joint_observable_orders hR hd M hw η field hZ f
    (soft_radius_centered_boundary_mem_two hR hd η field a b)
  have extract := (orders.2.1 s 1 0).2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at extract
  rw [extract, integral_congr_ae actual, integral_finset_sum _ (fun i _ => (per i).1)]
  simp only [(per _).2, Finset.sum_const_zero]

theorem soft_radius_sample_zero {R : ℝ} (hR : 1 ≤ R) (s : Finset TorusMode)
    (M w : ℝ) (h : Fin 4 → ℝ) (X : Fin 4 → Bool → Torus → ℝ) :
    softRadiusSampleWeight s R M w h (fun j b x => phaseMark 0 0 (X j b x)) =
      restoredCut (spinBox s) (softRadiusZeroSource hR M w h) := by
  let U := fun (_ : Fin 4) (_ : Bool) (_ : Torus) => (0 : ℝ)
  have mx : ∀ j b, Measurable (U j b) := fun _ _ => measurable_const
  have mom : ∀ j b (n : ℕ), MemLp (fun x => |U j b x| ^ n) 2 Mtorus := by
    intro j b n
    exact memLp_const (abs (0 : ℝ) ^ n)
  have eq := congrFun (soft_radius_sample_curve_cut hR M w h mx mom s) 0
  rw [Function.comp_apply, soft_radius_measured_zero hR M w 1 h 0 0 mx mom] at eq
  simpa only [soft_charge_mark_at_zero, pow_zero, softRadiusZeroSource] using eq

theorem soft_radius_finite_centered_zero {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (s : Finset TorusMode) (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) :
    (∫ t : SoftRadiusGeometrySample, (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ) *
      softRadiusJointCutWeight s R M w Z 0 t
      ∂((normalizedReturn d).prod η).prod (ν.prod ν)) = 0 := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let B := fun g : WilsonGeometry => restoredCut (spinBox s)
    (softRadiusZeroSource hR M w (fun j => (g.2 j : ℝ)))
  have mh : Measurable (fun g : WilsonGeometry => fun j => (g.2 j : ℝ)) :=
    measurable_pi_lambda _ fun j => measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
  obtain ⟨mb, C, _, cap⟩ := soft_radius_continuous_coefficient_control hR (spinBox s) M hw
    (softFiniteWeight (spinBox s)) (soft_finite_weight_smooth _).continuous
  have mB : Measurable B := by
    simpa only [soft_finite_weight_coordinates] using mb.comp mh
  have bound (g : WilsonGeometry) : ‖B g‖ ≤ C := by
    simpa only [soft_finite_weight_coordinates] using cap _ (fun j => (g.2 j).2)
  have raw := (soft_radius_prepared_centered_constant hR hd id measurable_id
    (measurePreserving_fst (μ := normalizedReturn d) (ν := η)) field hZ a b B mB bound).2
  have point (t : SoftRadiusGeometrySample) : softRadiusJointCutWeight s R M w Z 0 t = B t.1 :=
    soft_radius_sample_zero hR s M w _ (fun j b x => softRadiusJointReadout R Z t.1 t.2 (.inl (j,b,x)))
  simpa only [point, id_eq, mul_comm] using raw

/-- Both vanishing jets concern the actual centered full-source
expectation. They are obtained from its literal finite cutoffs,
whose derivatives were integrated before taking their limits. -/
theorem soft_radius_centered_zero_first {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) :
    softRadiusCenteredPartition hR M w hZ η ν d a b 0 = 0 ∧
      deriv (softRadiusCenteredPartition hR M w hZ η ν d a b) 0 = 0 := by
  let f := fun t : SoftRadiusGeometrySample => (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ)
  have orders := soft_radius_joint_observable_orders hR hd M hw η field hZ f
    (soft_radius_centered_boundary_mem_two hR hd η field a b)
  have zero := (orders.2.2 0 0).2.2
  have first := (orders.2.2 1 0).2.2
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at zero first
  constructor
  · apply tendsto_nhds_unique zero
    convert (tendsto_const_nhds : Tendsto (fun _ : Finset TorusMode => (0 : ℂ)) atTop (𝓝 0)) using 1
    funext s
    exact soft_radius_finite_centered_zero hR hd s M hw η field hZ a b
  · apply tendsto_nhds_unique first
    convert (tendsto_const_nhds : Tendsto (fun _ : Finset TorusMode => (0 : ℂ)) atTop (𝓝 0)) using 1
    funext s
    exact soft_radius_finite_centered_first hR hd s M hw η field hZ a b

end UV.WilsonSoft
