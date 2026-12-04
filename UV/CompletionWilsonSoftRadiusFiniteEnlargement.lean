import UV.CompletionWilsonSoftRadiusPhysicalSoftSign
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Stability of the actual order-two inverse coefficient under finite enlargement.

Every matrix entry is the same normalized boundary two-point source.
An independent collection of real boundary tests has an invertible
free Gram matrix. A selected free-orthogonal coordinate has the same
second inverse coefficient in every such finite matrix, because all
first covariance jets vanish. The other coordinates need not be
mutually orthogonal and no nonzero-charge off-diagonal entry is
assumed to vanish. This proves a regulator-stable fixed-order
coefficient; it does not assert existence of an infinite interacting
covariance inverse.
-/

noncomputable section
open MeasureTheory Matrix Finset Filter Set
open scoped Topology Matrix.Norms.L2Operator RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softBoundaryFrameEntry {ι : Type*} [Fintype ι] (i j : ι) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ i j : Matrix ι ι ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap.restrictScalars ℝ

theorem soft_real_matrix_inverse_selected_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ → Matrix ι ι ℂ} (hC : ContDiffAt ℝ 2 C 0)
    (unit : IsUnit (C 0)) (first : deriv C 0 = 0)
    {z : ℂ} (hz : z ≠ 0) (i : ι)
    (row : ∀ j, C 0 i j = if i = j then z⁻¹ else 0)
    (column : ∀ j, C 0 j i = if i = j then z⁻¹ else 0) :
    iteratedDeriv 2 (fun e => (Ring.inverse (C e)) i i) 0 =
      -(z ^ 2) * iteratedDeriv 2 (fun e => C e i i) 0 := by
  let S := Ring.inverse (C 0)
  have inverseRow (j : ι) : S i j = if i = j then z else 0 := by
    have product : z⁻¹ * S i j = (1 : Matrix ι ι ℂ) i j := by
      calc
        _ = (C 0 * S) i j := by simp [Matrix.mul_apply, row, ite_mul]
        _ = _ := congrArg (fun A : Matrix ι ι ℂ => A i j) (Ring.mul_inverse_cancel _ unit)
    have eq := congrArg (fun x : ℂ => z * x) product
    simpa [Matrix.one_apply, ← mul_assoc, hz, mul_ite] using eq
  have inverseColumn (j : ι) : S j i = if i = j then z else 0 := by
    have product : S j i * z⁻¹ = (1 : Matrix ι ι ℂ) j i := by
      calc
        _ = (S * C 0) j i := by simp [Matrix.mul_apply, column, mul_ite]
        _ = _ := congrArg (fun A : Matrix ι ι ℂ => A j i) (Ring.inverse_mul_cancel _ unit)
    have eq := congrArg (fun x : ℂ => x * z) product
    simpa [Matrix.one_apply, mul_assoc, hz, ite_mul, eq_comm] using eq
  have smoothInverse : ContDiffAt ℝ 2 (fun e => Ring.inverse (C e)) 0 := by
    have inv := contDiffAt_ringInverse ℝ unit.unit (n := 2)
    exact (show ContDiffAt ℝ 2 Ring.inverse (C 0) by simpa only [unit.unit_spec] using inv).comp 0 hC
  let E := softBoundaryFrameEntry i i
  rw [show iteratedDeriv 2 (fun e => (Ring.inverse (C e)) i i) 0 =
      E (iteratedDeriv 2 (fun e => Ring.inverse (C e)) 0) from soft_real_clm_second E smoothInverse,
    show iteratedDeriv 2 (fun e => C e i i) 0 = E (iteratedDeriv 2 C 0)
      from soft_real_clm_second E hC,
    soft_real_matrix_inverse_second hC unit first]
  change -((S * iteratedDeriv 2 C 0 * S) i i) = -(z ^ 2) * iteratedDeriv 2 C 0 i i
  simp only [Matrix.mul_apply, inverseRow, inverseColumn]
  simp [ite_mul, mul_ite]
  ring

def softRadiusBoundaryFrame {ι : Type*} {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (a : ι → FourierBoundaryPort) (e : ℝ) : Matrix ι ι ℂ :=
  fun i j => softRadiusBoundaryExpectation hR M w hZ η ν d (a i) (a j) e

def softRadiusBoundaryFrameGram {ι : Type*} (R : ℝ) (a : ι → FourierBoundaryPort) :
    Matrix ι ι ℂ :=
  (Matrix.gram ℝ (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2)).map Complex.ofReal

theorem soft_radius_boundary_frame_jets {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a : ι → FourierBoundaryPort) :
    let C := softRadiusBoundaryFrame hR M w hZ η ν d a
    ContDiffAt ℝ 2 C 0 ∧ C 0 = softRadiusBoundaryFrameGram R a ∧ deriv C 0 = 0 := by
  intro C
  have entry (i j : ι) := soft_radius_boundary_covariance_jets hR hd hw hM η field hZ (a i) (a j)
  have expand : C = fun e => ∑ i : ι, ∑ j : ι, (C e i j) • Matrix.single i j (1 : ℂ) := by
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
    exact (entry i j).2.1
  · ext i j
    let E := softBoundaryFrameEntry i j
    have derivative := (E.hasFDerivAt.comp_hasDerivAt 0
      (smooth.differentiableAt (by norm_num)).hasDerivAt).deriv
    change deriv C 0 i j = 0
    rw [← show deriv (fun e => C e i j) 0 = deriv C 0 i j from derivative]
    exact (entry i j).2.2.1

/-- Nondegeneracy of a finite collection of actual real Gaussian
tests supplies the free matrix inverse. It is a geometric linear
independence condition, not a source or derivative identity. -/
theorem soft_radius_boundary_frame_gram_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℝ) (a : ι → FourierBoundaryPort)
    (independent : LinearIndependent ℝ
      (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2)) :
    IsUnit (softRadiusBoundaryFrameGram R a) := by
  let G := Matrix.gram ℝ (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2)
  have realUnit : IsUnit G := (Matrix.posDef_gram_of_linearIndependent independent).isUnit
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  change (Complex.ofRealHom.mapMatrix G).det ≠ 0
  rw [← Complex.ofRealHom.map_det]
  exact Complex.ofReal_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp realUnit).ne_zero

/-- In any independent finite collection containing a selected
free-orthogonal transverse quadrature, the literal inverse-matrix
second derivative agrees with its scalar precision second derivative.
All other source entries and their second jets may be nonzero. -/
theorem soft_radius_boundary_enlargement_selected_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a : ι → FourierBoundaryPort)
    (independent : LinearIndependent ℝ
      (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0)
    (b : Bool) (i : ι) (selected : a i = (p, probe, softUnitQuadrature b))
    (orthogonal : ∀ j, j ≠ i →
      inner ℝ (softRadiusBoundaryTest R p probe (softUnitQuadrature b))
        (softRadiusBoundaryTest R (a j).1 (a j).2.1 (a j).2.2) = 0) :
    iteratedDeriv 2 (fun e => (softRadiusBoundaryFrame hR M w hZ η ν d a e)⁻¹ i i) 0 =
      iteratedDeriv 2 (softRadiusBoundaryPrecision hR M w hZ η ν d
        (p, probe, softUnitQuadrature b)) 0 := by
  let C := softRadiusBoundaryFrame hR M w hZ η ν d a
  let z : ℂ := softRadiusEnergy R p
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (div_pos (mode_energy_pos p.2) (sq_pos_of_pos (zero_lt_one.trans_le hR))))
  have jets := soft_radius_boundary_frame_jets hR hd hw hM η field hZ a
  have base : C 0 = softRadiusBoundaryFrameGram R a := jets.2.1
  have unit : IsUnit (C 0) := by
    rw [base]
    exact soft_radius_boundary_frame_gram_unit R a independent
  have row (j : ι) : C 0 i j = if i = j then z⁻¹ else 0 := by
    rw [base]
    change (inner ℝ (softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2)
      (softRadiusBoundaryTest R (a j).1 (a j).2.1 (a j).2.2) : ℂ) = _
    rw [selected]
    by_cases hj : j = i
    · subst j
      rw [selected, soft_radius_unit_boundary_gram hR p.2 probe hpj b, Complex.ofReal_inv]
      simp [z]
    · rw [orthogonal j hj, Complex.ofReal_zero, if_neg (Ne.symm hj)]
  have column (j : ι) : C 0 j i = if i = j then z⁻¹ else 0 := by
    rw [show C 0 j i = C 0 i j by
      rw [base]
      simp only [softRadiusBoundaryFrameGram, Matrix.map_apply, Matrix.gram_apply]
      rw [real_inner_comm]]
    exact row j
  have matrixJet := soft_real_matrix_inverse_selected_second jets.1 unit jets.2.2 hz i row column
  have scalarJets := soft_radius_boundary_covariance_jets hR hd hw hM η field hZ
    (p, probe, softUnitQuadrature b) (p, probe, softUnitQuadrature b)
  have scalarZero : softRadiusBoundaryExpectation hR M w hZ η ν d
      (p, probe, softUnitQuadrature b) (p, probe, softUnitQuadrature b) 0 = z⁻¹ := by
    rw [scalarJets.2.1, soft_radius_unit_boundary_gram hR p.2 probe hpj b, Complex.ofReal_inv]
  have scalarNonzero : softRadiusBoundaryExpectation hR M w hZ η ν d
      (p, probe, softUnitQuadrature b) (p, probe, softUnitQuadrature b) 0 ≠ 0 := by
    rw [scalarZero]
    exact inv_ne_zero hz
  have scalarJet := soft_real_inverse_second scalarJets.1 scalarNonzero scalarJets.2.2.1
  rw [scalarZero, inv_pow, div_inv_eq_mul] at scalarJet
  have matrixJet' : iteratedDeriv 2 (fun e => (softRadiusBoundaryFrame hR M w hZ η ν d a e)⁻¹ i i) 0 =
      -(z ^ 2) * iteratedDeriv 2 (softRadiusBoundaryExpectation hR M w hZ η ν d
        (p, probe, softUnitQuadrature b) (p, probe, softUnitQuadrature b)) 0 := by
    simpa only [Matrix.nonsing_inv_eq_ringInverse, C, softRadiusBoundaryFrame, selected] using matrixJet
  rw [matrixJet', show iteratedDeriv 2 (softRadiusBoundaryPrecision hR M w hZ η ν d
      (p, probe, softUnitQuadrature b)) 0 = _ from scalarJet]
  ring

def softRadiusEnlargedTaylorCorrection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (a : ι → FourierBoundaryPort) (selected : Bool ↪ ι) (electric : ℝ) : ℝ :=
  electric ^ 2 / 2 * (∑ b : Bool, iteratedDeriv 2
    (fun e => (softRadiusBoundaryFrame hR M w hZ η ν d a e)⁻¹ (selected b) (selected b)) 0).re /
      (2 * Real.pi * R) ^ 4

theorem soft_real_matrix_selected_trace_second {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ → Matrix ι ι ℂ} (hC : ContDiffAt ℝ 2 C 0)
    (unit : IsUnit (C 0)) (selected : Bool ↪ ι) :
    iteratedDeriv 2 (fun e => ∑ b : Bool, (Ring.inverse (C e)) (selected b) (selected b)) 0 =
      ∑ b : Bool, iteratedDeriv 2
        (fun e => (Ring.inverse (C e)) (selected b) (selected b)) 0 := by
  have smooth : ContDiffAt ℝ 2 (fun e => Ring.inverse (C e)) 0 := by
    have inverse := contDiffAt_ringInverse ℝ unit.unit (n := 2)
    exact (show ContDiffAt ℝ 2 Ring.inverse (C 0) by simpa only [unit.unit_spec] using inverse).comp 0 hC
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := ∑ b : Bool, softBoundaryFrameEntry (selected b) (selected b)
  have full := soft_real_clm_second L smooth
  have each (b : Bool) := soft_real_clm_second
    (softBoundaryFrameEntry (selected b) (selected b)) smooth
  have sumEq : L (iteratedDeriv 2 (fun e => Ring.inverse (C e)) 0) =
      ∑ b : Bool, iteratedDeriv 2
        (fun e => (Ring.inverse (C e)) (selected b) (selected b)) 0 := by
    simp only [L, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun b _ => (each b).symm)
  simpa only [L, ContinuousLinearMap.sum_apply] using full.trans sumEq

/-- The coefficient definition is the Taylor coefficient of the
actual selected trace of the enlarged ordinary inverse matrix.
The equality is justified by local smoothness of that inverse. -/
theorem soft_radius_enlarged_coefficient_is_actual_taylor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a : ι → FourierBoundaryPort)
    (independent : LinearIndependent ℝ
      (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2))
    (selected : Bool ↪ ι) (electric : ℝ) :
    softRadiusEnlargedTaylorCorrection hR M w hZ η ν d a selected electric =
      electric ^ 2 / 2 *
        (iteratedDeriv 2 (fun e => ∑ b : Bool,
          (softRadiusBoundaryFrame hR M w hZ η ν d a e)⁻¹ (selected b) (selected b)) 0).re /
            (2 * Real.pi * R) ^ 4 := by
  have jets := soft_radius_boundary_frame_jets hR hd hw hM η field hZ a
  have unit : IsUnit (softRadiusBoundaryFrame hR M w hZ η ν d a 0) := by
    rw [jets.2.1]
    exact soft_radius_boundary_frame_gram_unit R a independent
  unfold softRadiusEnlargedTaylorCorrection
  simp_rw [Matrix.nonsing_inv_eq_ringInverse]
  rw [soft_real_matrix_selected_trace_second jets.1 unit selected]

/-- The selected order-two coefficient is unchanged by every
independent finite enlargement orthogonal to the selected free
quadratures. This is an equality of actual inverse-matrix jets. -/
theorem soft_radius_boundary_enlargement_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R M w d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (hw : 0 ≤ w) (hM : 8 * (1 + w) ≤ M)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (a : ι → FourierBoundaryPort)
    (independent : LinearIndependent ℝ
      (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0)
    (selected : Bool ↪ ι) (hs : ∀ b, a (selected b) = (p, probe, softUnitQuadrature b))
    (orthogonal : ∀ b j, j ≠ selected b →
      inner ℝ (softRadiusBoundaryTest R p probe (softUnitQuadrature b))
        (softRadiusBoundaryTest R (a j).1 (a j).2.1 (a j).2.2) = 0)
    (electric : ℝ) :
    softRadiusEnlargedTaylorCorrection hR M w hZ η ν d a selected electric =
      softRadiusBoundaryTaylorCorrection hR M w hZ η ν d p probe electric := by
  have each (b : Bool) := soft_radius_boundary_enlargement_selected_second hR hd hw hM η field hZ
    a independent p probe hpj b (selected b) (hs b) (orthogonal b)
  rw [softRadiusEnlargedTaylorCorrection, softRadiusBoundaryTaylorCorrection,
    soft_radius_actual_matrix_precision_second hR hd hw hM η field hZ p probe hpj]
  simp_rw [each]
  simp only [Fintype.sum_bool, softUnitQuadrature, Bool.false_eq_true, if_false, if_true]
  rw [add_comm]

end UV.WilsonSoft
