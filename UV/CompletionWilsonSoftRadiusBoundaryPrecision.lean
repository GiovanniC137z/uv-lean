import UV.CompletionWilsonSoftRadiusVacuumNormalization

/-! The inverse of the literal normalized boundary covariance.

The numerator inserts the actual two boundary readouts into the
same full charged/photon expectation; the denominator is its actual
vacuum partition. The centered identity is then an algebraic
identity of these integrals. At zero charge the computed transverse
covariance is the inverse physical energy, so differentiating its
inverse supplies both the negative sign and the two amputation
factors. The two real quadratures are kept distinct.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softRadiusBoundaryObservable (R : ℝ) (Z : IntervalSlot → PhotonSample → ℝ)
    (a b : FourierBoundaryPort) (t : SoftRadiusGeometrySample) : ℂ :=
  ((softRadiusJointReadout R Z t.1 t.2 (.inr a) *
    softRadiusJointReadout R Z t.1 t.2 (.inr b) : ℝ) : ℂ)

def softRadiusBoundaryNumerator {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (a b : FourierBoundaryPort) (e : ℝ) : ℂ :=
  ∫ t : SoftRadiusGeometrySample, softRadiusBoundaryObservable R Z a b t *
    softRadiusJointWeight hR M w hZ e t ∂((normalizedReturn d).prod η).prod (ν.prod ν)

def softRadiusBoundaryExpectation {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (a b : FourierBoundaryPort) (e : ℝ) : ℂ :=
  softRadiusBoundaryNumerator hR M w hZ η ν d a b e /
    softRadiusVacuumPartition hR M w hZ η ν d e

def softUnitQuadrature (b : Bool) : ℂ := if b then Complex.I else 1

def softRadiusBoundaryPrecision {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (a : FourierBoundaryPort) (e : ℝ) : ℂ :=
  (softRadiusBoundaryExpectation hR M w hZ η ν d a a e)⁻¹

theorem soft_radius_boundary_observable_split {R : ℝ} (hR : 1 ≤ R)
    (Z : IntervalSlot → PhotonSample → ℝ) (a b : FourierBoundaryPort)
    (t : SoftRadiusGeometrySample) :
    softRadiusBoundaryObservable R Z a b t =
      (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ) +
        (inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
          (softRadiusBoundaryTest R b.1 b.2.1 b.2.2) : ℂ) := by
  rw [softRadiusBoundaryObservable, softRadiusCenteredBoundary, soft_radius_joint_boundary_covariance]
  push_cast
  ring

theorem soft_radius_boundary_observable_mem_two {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (a b : FourierBoundaryPort) :
    MemLp (softRadiusBoundaryObservable R Z a b) 2
      (((normalizedReturn d).prod η).prod (ν.prod ν)) := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  apply ((soft_radius_centered_boundary_mem_two hR hd η field a b).add (memLp_const _)).ae_eq
  exact .of_forall fun t => (soft_radius_boundary_observable_split hR Z a b t).symm

theorem soft_radius_boundary_numerator_split {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) (e : ℝ) :
    softRadiusBoundaryNumerator hR M w hZ η ν d a b e =
      softRadiusCenteredPartition hR M w hZ η ν d a b e +
        (inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
          (softRadiusBoundaryTest R b.1 b.2.1 b.2.2) : ℂ) *
            softRadiusVacuumPartition hR M w hZ η ν d e := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let K : ℂ := inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
    (softRadiusBoundaryTest R b.1 b.2.1 b.2.2)
  have iN := (soft_radius_joint_observable_orders hR hd M hw η field hZ
    (fun t => (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ))
    (soft_radius_centered_boundary_mem_two hR hd η field a b)).2.2 0 e
  have iP := (soft_radius_joint_observable_orders hR hd M hw η field hZ
    (fun _ => (1 : ℂ)) (memLp_const 1)).2.2 0 e
  simp only [iteratedDeriv_zero, one_mul] at iN iP
  unfold softRadiusBoundaryNumerator
  simp_rw [soft_radius_boundary_observable_split hR Z a b, add_mul]
  rw [integral_add iN.1 (iP.1.const_mul K), integral_const_mul]
  rfl

theorem soft_radius_boundary_covariance_jets {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a b : FourierBoundaryPort) :
    let C := softRadiusBoundaryExpectation hR M w hZ η ν d a b
    let N := softRadiusCenteredPartition hR M w hZ η ν d a b
    let P := softRadiusVacuumPartition hR M w hZ η ν d
    ContDiffAt ℝ 2 C 0 ∧
      C 0 = (inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
        (softRadiusBoundaryTest R b.1 b.2.1 b.2.2) : ℂ) ∧
      deriv C 0 = 0 ∧ iteratedDeriv 2 C 0 = iteratedDeriv 2 N 0 / P 0 := by
  intro C N P
  let K : ℂ := inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
    (softRadiusBoundaryTest R b.1 b.2.1 b.2.2)
  have hP := soft_radius_vacuum_smooth hR hd M hw η field hZ
  have hp : P 0 ≠ 0 := by
    intro he
    have positive := (soft_radius_vacuum_zero_positive hR hd hw hM η field hZ).2
    change 0 < (P 0).re at positive
    rw [he, Complex.zero_re] at positive
    exact (lt_irrefl 0) positive
  have numerator := (soft_radius_joint_observable_orders hR hd M hw η field hZ
    (softRadiusBoundaryObservable R Z a b)
    (soft_radius_boundary_observable_mem_two hR hd η field a b)).1
  have smooth : ContDiffAt ℝ 2 C 0 := by
    change ContDiffAt ℝ 2 (fun e => softRadiusBoundaryNumerator hR M w hZ η ν d a b e / P e) 0
    simp_rw [div_eq_mul_inv]
    exact (contDiff_infty.mp numerator 2).contDiffAt.mul ((contDiff_infty.mp hP 2).contDiffAt.inv hp)
  have identity (e : ℝ) (he : P e ≠ 0) : C e = K + N e / P e := by
    rw [show C e = softRadiusBoundaryNumerator hR M w hZ η ν d a b e / P e by rfl,
      soft_radius_boundary_numerator_split hR hd M hw η field hZ a b e]
    change (N e + K * P e) / P e = K + N e / P e
    field_simp [he]
    ring
  have near : C =ᶠ[𝓝 (0 : ℝ)] (fun e => K + N e / P e) :=
    (hP.continuous.continuousAt.eventually_ne hp).mono identity
  have jets := soft_radius_normalized_centered_second hR hd hw hM η field hZ a b
  have zero : N 0 = 0 := (soft_radius_centered_zero_first hR hd M hw η field hZ a b).1
  refine ⟨smooth, ?_, ?_, ?_⟩
  · rw [identity 0 hp, zero, zero_div, add_zero]
  · rw [near.deriv_eq, deriv_const_add, jets.1]
  · rw [near.iteratedDeriv_eq 2, iteratedDeriv_const_add (by norm_num), jets.2]

theorem soft_radius_unit_boundary_gram {R : ℝ} (hR : 1 ≤ R)
    {p : TorusMode} (hp : p ≠ 0) (probe : Fin 4) (hpj : p probe = 0) (b : Bool) :
    inner ℝ (softRadiusBoundaryTest R p probe (softUnitQuadrature b))
      (softRadiusBoundaryTest R p probe (softUnitQuadrature b)) = (softRadiusEnergy R p)⁻¹ := by
  have gram := soft_radius_boundary_unit_quadratures (zero_lt_one.trans_le hR) hp probe hpj
  cases b
  · exact gram.1
  · exact gram.2.1

/-- Differentiating the inverse of the actual normalized covariance
produces the negative of the connected response with its two actual
inverse covariance factors. No sign or amputation is stipulated. -/
theorem soft_radius_boundary_precision_second {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    {p : TorusMode} (hp : p ≠ 0) (probe : Fin 4) (hpj : p probe = 0) (b : Bool) :
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, softUnitQuadrature b)
    iteratedDeriv 2 (softRadiusBoundaryPrecision hR M w hZ η ν d A) 0 =
      -(softRadiusEnergy R p : ℂ) ^ 2 *
        iteratedDeriv 2 (softRadiusCenteredPartition hR M w hZ η ν d A A) 0 /
          softRadiusVacuumPartition hR M w hZ η ν d 0 := by
  intro A
  have jets := soft_radius_boundary_covariance_jets hR hd hw hM η field hZ A A
  have zero : softRadiusBoundaryExpectation hR M w hZ η ν d A A 0 =
      ((softRadiusEnergy R p : ℂ))⁻¹ := by
    rw [jets.2.1, soft_radius_unit_boundary_gram hR hp probe hpj, Complex.ofReal_inv]
  have hz : (softRadiusEnergy R p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (div_pos (mode_energy_pos hp) (sq_pos_of_pos (zero_lt_one.trans_le hR))))
  have nonzero : softRadiusBoundaryExpectation hR M w hZ η ν d A A 0 ≠ 0 := by
    rw [zero]
    exact inv_ne_zero hz
  have inverse := soft_real_inverse_second jets.1 nonzero jets.2.2.1
  rw [jets.2.2.2, zero] at inverse
  rw [show iteratedDeriv 2 (softRadiusBoundaryPrecision hR M w hZ η ν d A) 0 = _ from inverse,
    inv_pow, div_inv_eq_mul]
  ring

end UV.WilsonSoft
