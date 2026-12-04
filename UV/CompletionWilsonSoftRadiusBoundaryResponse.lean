import UV.CompletionWilsonSoftRadiusBoundaryMatrix
import UV.CompletionWilsonSoftHistoryHessian

/-! The actual inverse boundary covariance coefficient and its history factor.

The coefficient is defined from the ordinary inverse of the joint
cosine/sine covariance matrix. Its electric Taylor factor is one half
of the second derivative. The two connected Wick contractions cancel
that half exactly once. Polarization then identifies their sum with
the mixed derivative of the actual nonlinear two-source determinant.
The product geometry law factors the independent common return, while
the vacuum denominator is the actual positive zero-field history
partition. No source-to-response equality is imposed as a hypothesis.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softRadiusMixedJet {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    (probe : Fin 4) (p : TorusMode) (h : SoftHistory) : ℂ :=
  deriv (fun x : ℂ => deriv
    (fun y : ℂ => softNonlinearWeight hR M w 1 h probe p (x, y)) 0) 0

theorem soft_radius_mixed_jet_measurable {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    (probe : Fin 4) (p : TorusMode) :
    Measurable (softRadiusMixedJet hR M w probe p) :=
  soft_measurable_complex_derivative
    (fun h x => deriv (fun y : ℂ => softNonlinearWeight hR M w 1 h probe p (x, y)) 0)
    (fun x => soft_weight_partial_measurable hR M w 1 probe p x 0)
    (fun h => soft_weight_partial_holomorphic hR M w 1 h probe p 0) 0

/-- The ratio here is obtained by differentiating the normalized
logarithm after the actual history integral. Both first derivatives
have already been proved to vanish for this source. -/
theorem soft_radius_history_response_ratio {R M w : ℝ} (hR : 1 ≤ R)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (probe : Fin 4) {p : TorusMode} (hp : p ≠ 0) (hpj : p probe = 0)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η] :
    softHistoryResponse hR M w 1 probe p (softRadiusHistoryLaw η) =
      (-(∫ h, softRadiusMixedJet hR M w probe p h ∂softRadiusHistoryLaw η) /
        softHistoryPartition hR M w 1 probe p (softRadiusHistoryLaw η) (0, 0)).re /
          (2 * Real.pi * R) ^ 4 := by
  letI := soft_radius_history_probability η
  have support := soft_radius_history_support η
  have positive := soft_history_zero_partition_positive hR hw hM 1 probe p
    (softRadiusHistoryLaw η) support
  have nonzero : softHistoryPartition hR M w 1 probe p (softRadiusHistoryLaw η) (0, 0) ≠ 0 := by
    intro he
    have eq := congrArg Complex.re he
    simp only [Complex.zero_re] at eq
    exact positive.2.ne' eq
  have hMp : 0 < M := by linarith
  have first := soft_history_first_zero hR hw hM 1 probe p hp hpj
    (softRadiusHistoryLaw η) support
  have mixed := soft_history_mixed_jet hR hMp hw 1 probe p
    (softRadiusHistoryLaw η) support 0 0
  have logJet := soft_mixed_negative_log nonzero first.1
    (fun x => (soft_history_second_jet hR hMp hw 1 probe p
      (softRadiusHistoryLaw η) support x 0).2.differentiableAt) mixed.2 first.2.deriv
  unfold softHistoryResponse
  rw [logJet]
  simp only [softRadiusMixedJet, zero_mul, zero_div, zero_sub, neg_div]

theorem soft_radius_transfer_history_factor {R : ℝ} (hR : 1 ≤ R) (M w d : ℝ) (hd : 0 < d)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η] (probe : Fin 4) (p : TorusMode) :
    (∫ g : WilsonGeometry, (softRadiusTransferSquare R p g : ℂ) *
      softRadiusMixedJet hR M w probe p (fun j => (g.2 j : ℝ))
        ∂(normalizedReturn d).prod η) =
      ((∫ L : VisitDepth, wilsonBoundaryTransfer L (softRadiusEnergy R p) ^ 2
        ∂normalizedReturn d : ℝ) : ℂ) *
          (∫ h, softRadiusMixedJet hR M w probe p h ∂softRadiusHistoryLaw η) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  change (∫ g : VisitDepth × (Fin 4 → HopLength),
    ((wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ) *
      softRadiusMixedJet hR M w probe p (fun j => (g.2 j : ℝ))
        ∂(normalizedReturn d).prod η) = _
  rw [integral_prod_mul (fun v : VisitDepth => ((wilsonBoundaryTransfer v (softRadiusEnergy R p) ^ 2 : ℝ) : ℂ))
      (fun h : Fin 4 → HopLength => softRadiusMixedJet hR M w probe p (fun j => (h j : ℝ))),
    integral_complex_ofReal, softRadiusHistoryLaw,
    integral_map soft_radius_history_coercion_measurable.aemeasurable
      (soft_radius_mixed_jet_measurable hR M w probe p).aestronglyMeasurable]

/-- Both quadratures are entries of the same actual covariance
matrix; their connected derivatives are polarized before any
history or return factor is simplified. -/
theorem soft_radius_precision_trace_connected {R M w d : ℝ}
    (hR : 1 ≤ R) (hd : 0 < d) (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0) :
    iteratedDeriv 2 (fun e => ((softRadiusBoundaryMatrix hR M w hZ η ν d p probe e)⁻¹).trace) 0 =
      -2 * (∫ g : WilsonGeometry, (softRadiusTransferSquare R p g : ℂ) *
        softRadiusMixedJet hR M w probe p (fun j => (g.2 j : ℝ))
          ∂(normalizedReturn d).prod η) /
            softRadiusVacuumPartition hR M w hZ η ν d 0 := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  let τ := fun g : WilsonGeometry => (softRadiusTransferSquare R p g : ℂ)
  let Q := fun a : ℂ => fun g : WilsonGeometry =>
    iteratedDeriv 2 (fun e : ℝ => softNonlinearWeight hR M w 1
      (fun j => (g.2 j : ℝ)) probe p (e • softQuadratureAmplitudes a)) 0
  have integrable (a : ℂ) : Integrable (fun g => τ g * Q a g) ρ :=
    (soft_radius_quadrature_observable_orders hR M hw ρ p probe a τ
      (soft_radius_transfer_square_mem_two hR p.2 ρ)).2.2 2 0 |>.1
  have polarization : (∫ g, τ g * Q 1 g ∂ρ) + (∫ g, τ g * Q Complex.I g ∂ρ) =
      ∫ g, τ g * softRadiusMixedJet hR M w probe p (fun j => (g.2 j : ℝ)) ∂ρ := by
    rw [← integral_add (integrable 1) (integrable Complex.I)]
    apply integral_congr_ae
    filter_upwards with g
    rw [← mul_add]
    congr 1
    exact soft_radius_full_quadrature_polarization hR M w (fun j => (g.2 j : ℝ)) probe p
  have precision (b : Bool) := soft_radius_boundary_precision_second hR hd hw hM η field hZ
    p.2 probe hpj b
  have connected (a : ℂ) := soft_radius_full_source_connected_second hR hd M hw η field hZ
    p.2 probe hpj a
  have first := precision false
  have second := precision true
  simp only [softUnitQuadrature, Bool.false_eq_true, if_false, if_true] at first second
  rw [soft_radius_actual_matrix_precision_second hR hd hw hM η field hZ p probe hpj,
    first, second]
  calc
    _ = -((softRadiusEnergy R p : ℂ) ^ 2 *
          iteratedDeriv 2 (softRadiusCenteredPartition hR M w hZ η ν d
            (p, probe, 1) (p, probe, 1)) 0) /
          softRadiusVacuumPartition hR M w hZ η ν d 0 -
        ((softRadiusEnergy R p : ℂ) ^ 2 *
          iteratedDeriv 2 (softRadiusCenteredPartition hR M w hZ η ν d
            (p, probe, Complex.I) (p, probe, Complex.I)) 0) /
          softRadiusVacuumPartition hR M w hZ η ν d 0 := by ring
    _ = -2 * ((∫ g, τ g * Q 1 g ∂ρ) + (∫ g, τ g * Q Complex.I g ∂ρ)) /
          softRadiusVacuumPartition hR M w hZ η ν d 0 := by
      rw [connected 1, connected Complex.I]
      ring
    _ = _ := by rw [polarization]

/-- The polarized order-two correction is the actual electric
Taylor coefficient of the trace of the joint inverse covariance,
per charged torus volume. The Taylor factor is included here once. -/
def softRadiusBoundaryTaylorCorrection {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (electric : ℝ) : ℝ :=
  electric ^ 2 / 2 *
    (iteratedDeriv 2 (fun e : ℝ =>
      ((softRadiusBoundaryMatrix hR M w hZ η ν d p probe e)⁻¹).trace) 0).re /
        (2 * Real.pi * R) ^ 4

/-- The physical boundary coefficient equals the mixed Hessian
of the actual history partition times its independent common-return
transfer. All source, expectation, inverse and normalization steps
on the left are literal constructions. -/
theorem soft_radius_actual_boundary_response {R M w d : ℝ}
    (hR : 1 ≤ R) (hd : 0 < d) (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0)
    (electric : ℝ) :
    softRadiusBoundaryTaylorCorrection hR M w hZ η ν d p probe electric =
      electric ^ 2 * softHistoryResponse hR M w 1 probe p (softRadiusHistoryLaw η) *
        (∫ L : VisitDepth, wilsonBoundaryTransfer L (softRadiusEnergy R p) ^ 2
          ∂normalizedReturn d) := by
  let T : ℝ := ∫ L : VisitDepth, wilsonBoundaryTransfer L (softRadiusEnergy R p) ^ 2
    ∂normalizedReturn d
  let J : ℂ := ∫ h, softRadiusMixedJet hR M w probe p h ∂softRadiusHistoryLaw η
  let P : ℂ := softHistoryPartition hR M w 1 probe p (softRadiusHistoryLaw η) (0, 0)
  rw [softRadiusBoundaryTaylorCorrection,
    soft_radius_precision_trace_connected hR hd hw hM η field hZ p probe hpj,
    soft_radius_transfer_history_factor hR M w d hd η probe p,
    soft_radius_vacuum_zero_history hR hd M w η field hZ probe p,
    soft_radius_history_response_ratio hR hw hM probe p.2 hpj η]
  change electric ^ 2 / 2 * (-2 * ((T : ℂ) * J) / P).re /
      (2 * Real.pi * R) ^ 4 =
    electric ^ 2 * ((-J / P).re / (2 * Real.pi * R) ^ 4) * T
  have algebra : -2 * ((T : ℂ) * J) / P = ((2 * T : ℝ) : ℂ) * (-J / P) := by
    push_cast
    ring
  rw [algebra]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end UV.WilsonSoft
