import UV.CompletionWilsonSoftRadiusBoundaryPrecision
import Mathlib.Data.Matrix.Basis

/-! Ordinary inverse of the joint two-quadrature covariance matrix.

All entries are expectations of actual pairs of boundary readouts.
Their first electric derivatives vanish, including the off-diagonal
ones. Therefore the second derivative of the ordinary matrix inverse
is -C0^{-1} C'' C0^{-1}. Its trace agrees at this order with the sum
of the two scalar precision derivatives, by a derived matrix identity.
The final observable can consequently use the actual joint inverse
without assuming that its off-diagonal perturbations vanish.
-/

noncomputable section
open MeasureTheory Matrix Finset Filter Set
open scoped Topology Matrix.Norms.L2Operator
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_real_clm_second {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) :
    iteratedDeriv 2 (fun e => L (f e)) 0 = L (iteratedDeriv 2 f 0) := by
  have first : deriv (fun e => L (f e)) =ᶠ[𝓝 (0 : ℝ)] (fun e => L (deriv f e)) := by
    filter_upwards [hf.eventually (by norm_num)] with e he
    exact (L.hasFDerivAt.comp_hasDerivAt e (he.differentiableAt (by norm_num)).hasDerivAt).deriv
  have smooth : ContDiffAt ℝ 1 (deriv f) 0 := by
    simpa only [fderiv_deriv] using
      (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply
        (show ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) 0 from contDiffAt_const)
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [first.deriv_eq]
  exact (L.hasFDerivAt.comp_hasDerivAt 0 (smooth.differentiableAt (by norm_num)).hasDerivAt).deriv

theorem soft_real_matrix_inverse_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ → Matrix ι ι ℂ} (hC : ContDiffAt ℝ 2 C 0)
    (unit : IsUnit (C 0)) (first : deriv C 0 = 0) :
    iteratedDeriv 2 (fun e => Ring.inverse (C e)) 0 =
      -(Ring.inverse (C 0) * iteratedDeriv 2 C 0 * Ring.inverse (C 0)) := by
  let S := fun e => Ring.inverse (C e)
  have inverseJet (e : ℝ) (hu : IsUnit (C e)) (hd : DifferentiableAt ℝ C e) :
      HasDerivAt S (-(S e * deriv C e * S e)) e := by
    have inv := hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit
    have h := (show HasFDerivAt Ring.inverse _ (C e) by simpa only [hu.unit_spec] using inv).comp_hasDerivAt e hd.hasDerivAt
    simpa [S, ← Ring.inverse_unit hu.unit, hu.unit_spec, mul_assoc] using h
  have nearUnit : ∀ᶠ e in 𝓝 (0 : ℝ), IsUnit (C e) :=
    hC.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds unit)
  have derivative : deriv S =ᶠ[𝓝 (0 : ℝ)] (fun e => -(S e * deriv C e * S e)) := by
    filter_upwards [nearUnit, hC.eventually (by norm_num)] with e he hc
    exact (inverseJet e he (hc.differentiableAt (by norm_num))).deriv
  have smooth : ContDiffAt ℝ 1 (deriv C) 0 := by
    simpa only [fderiv_deriv] using
      (hC.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).clm_apply
        (show ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) 0 from contDiffAt_const)
  have dS := inverseJet 0 unit (hC.differentiableAt (by norm_num))
  have dC := (smooth.differentiableAt (by norm_num)).hasDerivAt
  have second := ((dS.fun_mul dC).fun_mul dS).neg.deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [derivative.deriv_eq]
  simpa only [first, mul_zero, zero_mul, neg_zero, zero_add, add_zero] using second

def softBoundaryMatrixEntry (i j : Bool) : Matrix Bool Bool ℂ →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j : Matrix Bool Bool ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap.restrictScalars ℝ

set_option maxHeartbeats 650000 in
theorem soft_boundary_matrix_precision_trace {C : ℝ → Matrix Bool Bool ℂ}
    (hC : ContDiffAt ℝ 2 C 0) {z : ℂ} (hz : z ≠ 0)
    (zero : C 0 = z⁻¹ • (1 : Matrix Bool Bool ℂ)) (first : deriv C 0 = 0) :
    iteratedDeriv 2 (fun e => (Ring.inverse (C e)).trace) 0 =
      iteratedDeriv 2 (fun e => (C e false false)⁻¹) 0 +
        iteratedDeriv 2 (fun e => (C e true true)⁻¹) 0 := by
  have unit : IsUnit (C 0) := by
    rw [zero, Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_ne_zero.mpr
    simp [hz]
  have invZero : Ring.inverse (C 0) = z • (1 : Matrix Bool Bool ℂ) := by
    rw [zero, ← Matrix.nonsing_inv_eq_ringInverse]
    apply Matrix.inv_eq_right_inv
    simp [hz]
  have hS : ContDiffAt ℝ 2 (fun e => Ring.inverse (C e)) 0 := by
    have inverse := contDiffAt_ringInverse ℝ unit.unit (n := 2)
    exact (show ContDiffAt ℝ 2 Ring.inverse (C 0) by simpa only [unit.unit_spec] using inverse).comp 0 hC
  let tr := ((Matrix.traceLinearMap Bool ℂ ℂ).toContinuousLinearMap).restrictScalars ℝ
  have diag (b : Bool) :
      iteratedDeriv 2 (fun e => (C e b b)⁻¹) 0 =
        -(z ^ 2) * (iteratedDeriv 2 C 0 b b) := by
    let E := softBoundaryMatrixEntry b b
    have he : ContDiffAt ℝ 2 (fun e => C e b b) 0 := E.contDiff.contDiffAt.comp 0 hC
    have hzero : C 0 b b = z⁻¹ := by simp [zero]
    have hfirst : deriv (fun e => C e b b) 0 = 0 := by
      have h := (E.hasFDerivAt.comp_hasDerivAt 0 (hC.differentiableAt (by norm_num)).hasDerivAt).deriv
      simpa only [first, map_zero] using h
    have hn : C 0 b b ≠ 0 := by rw [hzero]; exact inv_ne_zero hz
    rw [soft_real_inverse_second he hn hfirst, hzero, inv_pow, div_inv_eq_mul,
      show iteratedDeriv 2 (fun e => C e b b) 0 =
        E (iteratedDeriv 2 C 0) from soft_real_clm_second E hC]
    change -(iteratedDeriv 2 C 0 b b) * z ^ 2 = -(z ^ 2) * (iteratedDeriv 2 C 0 b b)
    ring
  rw [show iteratedDeriv 2 (fun e => (Ring.inverse (C e)).trace) 0 =
      tr (iteratedDeriv 2 (fun e => Ring.inverse (C e)) 0) from soft_real_clm_second tr hS,
    soft_real_matrix_inverse_second hC unit first, invZero, diag false, diag true]
  simp only [tr, map_neg, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    smul_smul]
  change -((z * z) • iteratedDeriv 2 C 0).trace = _
  rw [Matrix.trace_smul]
  simp only [Matrix.trace, Fintype.sum_bool, Matrix.diag_apply, smul_eq_mul]
  ring

def softRadiusBoundaryMatrix {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (e : ℝ) : Matrix Bool Bool ℂ :=
  fun i j => softRadiusBoundaryExpectation hR M w hZ η ν d
    (p, probe, softUnitQuadrature i) (p, probe, softUnitQuadrature j) e

theorem soft_radius_boundary_matrix_jets {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0) :
    let C := softRadiusBoundaryMatrix hR M w hZ η ν d p probe
    ContDiffAt ℝ 2 C 0 ∧ C 0 = ((softRadiusEnergy R p : ℂ))⁻¹ • (1 : Matrix Bool Bool ℂ) ∧
      deriv C 0 = 0 := by
  intro C
  have entry (i j : Bool) := soft_radius_boundary_covariance_jets hR hd hw hM η field hZ
    (p, probe, softUnitQuadrature i) (p, probe, softUnitQuadrature j)
  have expand : C = fun e => ∑ i : Bool, ∑ j : Bool, (C e i j) • Matrix.single i j (1 : ℂ) := by
    funext e
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single (C e)
  have smooth : ContDiffAt ℝ 2 C 0 := by
    rw [expand]
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    let L := ((1 : ℂ →L[ℂ] ℂ).smulRight (Matrix.single i j (1 : ℂ))).restrictScalars ℝ
    exact L.contDiff.contDiffAt.comp 0 (entry i j).1
  refine ⟨smooth, ?_, ?_⟩
  · ext i j
    change softRadiusBoundaryExpectation hR M w hZ η ν d
      (p, probe, softUnitQuadrature i) (p, probe, softUnitQuadrature j) 0 = _
    rw [(entry i j).2.1]
    have gram := soft_radius_boundary_unit_quadratures (zero_lt_one.trans_le hR) p.2 probe hpj
    cases i <;> cases j <;>
      simp only [softUnitQuadrature, Bool.false_eq_true, if_false,
        Matrix.smul_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false,
        if_pos, smul_eq_mul, mul_one, mul_zero]
    · rw [gram.1, Complex.ofReal_inv]
    · rw [gram.2.2, Complex.ofReal_zero]
    · rw [real_inner_comm, gram.2.2, Complex.ofReal_zero]
    · rw [gram.2.1, Complex.ofReal_inv]
  · ext i j
    let E := softBoundaryMatrixEntry i j
    have derivative := (E.hasFDerivAt.comp_hasDerivAt 0 (smooth.differentiableAt (by norm_num)).hasDerivAt).deriv
    change deriv C 0 i j = 0
    rw [← show deriv (fun e => C e i j) 0 = deriv C 0 i j from derivative]
    exact (entry i j).2.2.1

/-- The actual two-mode covariance is inverted as a matrix. Its
off-diagonal first jets vanish by the same odd Wick identity, so
the trace coefficient is exactly the sum used in polarization. -/
theorem soft_radius_actual_matrix_precision_second {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0) :
    iteratedDeriv 2 (fun e => ((softRadiusBoundaryMatrix hR M w hZ η ν d p probe e)⁻¹).trace) 0 =
      iteratedDeriv 2 (softRadiusBoundaryPrecision hR M w hZ η ν d (p, probe, 1)) 0 +
        iteratedDeriv 2 (softRadiusBoundaryPrecision hR M w hZ η ν d (p, probe, Complex.I)) 0 := by
  have jets := soft_radius_boundary_matrix_jets hR hd hw hM η field hZ p probe hpj
  have hz : (softRadiusEnergy R p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (div_pos (mode_energy_pos p.2) (sq_pos_of_pos (zero_lt_one.trans_le hR))))
  simpa only [Matrix.nonsing_inv_eq_ringInverse, softRadiusBoundaryMatrix,
    softRadiusBoundaryPrecision, softUnitQuadrature, Bool.false_eq_true, if_false, if_true] using
    soft_boundary_matrix_precision_trace jets.1 hz jets.2.1 jets.2.2

end UV.WilsonSoft
