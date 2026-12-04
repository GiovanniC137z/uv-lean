import UV.CompletionWilsonSoftRadiusFiniteEnlargement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Actual Fourier-test geometry for the stable boundary inverse coefficient.

At a transverse component the free covariance row is diagonal in
the component label. Different opposite-momentum pairs are also
orthogonal. The only remaining same-component amplitudes belong
to the real cosine/sine plane, so an independent enlargement cannot
add one of them. Thus free orthogonality at the selected pair is
derived for every independent finite collection of actual Fourier
tests. Every finite test span admits such an independent collection
containing the selected pair; longitudinal redundancy is removed
without losing any observable in the finite span.
-/

noncomputable section
open MeasureTheory Matrix Finset Filter Set
open scoped Topology ComplexConjugate RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

def softRadiusBoundaryTestLinear (R : ℝ) (p : TorusMode) (j : Fin 4) :
    ℂ →L[ℝ] PhotonHilbert :=
  let single := fun k : TorusMode =>
    ((lp.singleContinuousLinearMap ℂ (fun _ : TorusMode => PhotonFiber) 2 k).comp
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (visitRootColumn 0 k j))).restrictScalars ℝ
  R • (single p + (single (-p)).comp Complex.conjCLE.toContinuousLinearMap)

theorem soft_radius_boundary_test_linear_apply (R : ℝ) (p : TorusMode) (j : Fin 4) (c : ℂ) :
    softRadiusBoundaryTestLinear R p j c = softRadiusBoundaryTest R p j c := by
  rw [soft_radius_boundary_test_scale]
  rfl

theorem soft_radius_boundary_test_real_decomposition (R : ℝ) (p : TorusMode) (j : Fin 4) (c : ℂ) :
    softRadiusBoundaryTest R p j c =
      c.re • softRadiusBoundaryTest R p j 1 + c.im • softRadiusBoundaryTest R p j Complex.I := by
  have amplitude : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  calc
    _ = softRadiusBoundaryTestLinear R p j c := (soft_radius_boundary_test_linear_apply R p j c).symm
    _ = softRadiusBoundaryTestLinear R p j (c.re • (1 : ℂ) + c.im • Complex.I) := congrArg _ amplitude
    _ = _ := by rw [map_add, map_smul, map_smul,
      soft_radius_boundary_test_linear_apply, soft_radius_boundary_test_linear_apply]

theorem soft_radius_boundary_test_reverse (R : ℝ) (p : TorusMode) (j : Fin 4) (c : ℂ) :
    softRadiusBoundaryTest R (-p) j c = softRadiusBoundaryTest R p j (conj c) := by
  rw [soft_radius_boundary_test_scale, soft_radius_boundary_test_scale]
  congr 1
  simpa only [Complex.conj_conj] using real_mode_conjugate p j (conj c)

theorem soft_radius_boundary_different_pairs (R : ℝ) {p q : TorusMode}
    (hpq : p ≠ q) (hpnq : p ≠ -q) (i j : Fin 4) (a b : ℂ) :
    inner ℝ (softRadiusBoundaryTest R p i a) (softRadiusBoundaryTest R q j b) = 0 := by
  have hnpq : -p ≠ q := by
    intro he
    apply hpnq
    simpa only [neg_neg] using congrArg (fun k : TorusMode => -k) he
  have hnn : -p ≠ -q := fun eq => hpq (neg_injective eq)
  simp only [soft_radius_boundary_test_scale, real_inner_smul_left, real_inner_smul_right,
    boundaryFourierTest, inner_add_left, inner_add_right,
    single_boundary_orthogonal p q hpq, single_boundary_orthogonal p (-q) hpnq,
    single_boundary_orthogonal (-p) q hnpq, single_boundary_orthogonal (-p) (-q) hnn,
    add_zero, mul_zero]

theorem soft_radius_boundary_different_components (R : ℝ) {p : TorusMode}
    (hp : p ≠ 0) (i j : Fin 4) (hpi : p i = 0) (hij : i ≠ j) (a b : ℂ) :
    inner ℝ (softRadiusBoundaryTest R p i a) (softRadiusBoundaryTest R p j b) = 0 := by
  have hpn : p ≠ -p := by
    intro he
    apply hp
    funext k
    have hk := congrFun he k
    change p k = -(p k) at hk
    change p k = 0
    omega
  have hni : (-p) i = 0 := by simp [hpi]
  simp only [soft_radius_boundary_test_scale, real_inner_smul_left, real_inner_smul_right,
    boundaryFourierTest, inner_add_left, inner_add_right,
    single_boundary_orthogonal p (-p) hpn,
    single_boundary_orthogonal (-p) p (Ne.symm hpn),
    single_boundary_gram, soft_transverse_coordinate_row i hpi j,
    soft_transverse_coordinate_row i hni j, if_neg hij,
    zero_div, Complex.ofReal_zero, mul_zero, Complex.zero_re, add_zero]

theorem soft_radius_unit_quadratures_independent {R : ℝ} (hR : 1 ≤ R)
    {p : TorusMode} (hp : p ≠ 0) (probe : Fin 4) (hpj : p probe = 0) :
    LinearIndependent ℝ (fun b : Bool => softRadiusBoundaryTest R p probe (softUnitQuadrature b)) := by
  have energy : 0 < softRadiusEnergy R p :=
    div_pos (mode_energy_pos hp) (sq_pos_of_pos (zero_lt_one.trans_le hR))
  have gram := soft_radius_boundary_unit_quadratures (zero_lt_one.trans_le hR) hp probe hpj
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro b zero
    have positive := inv_pos.mpr energy
    rw [← soft_radius_unit_boundary_gram hR hp probe hpj b, zero, inner_zero_left] at positive
    exact (lt_irrefl 0) positive
  · intro b c different
    cases b <;> cases c
    · exact (different rfl).elim
    · exact gram.2.2
    · rw [real_inner_comm]
      exact gram.2.2
    · exact (different rfl).elim

/-- The apparent free-orthogonality premise of an inverse-matrix
coefficient is automatic for any independent collection of the
actual Fourier component tests containing both selected quadratures. -/
theorem soft_radius_fourier_enlargement_orthogonal {ι : Type*}
    {R : ℝ} (hR : 1 ≤ R) (a : ι → FourierBoundaryPort)
    (independent : LinearIndependent ℝ
      (fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2))
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0)
    (selected : Bool ↪ ι) (hs : ∀ b, a (selected b) = (p, probe, softUnitQuadrature b)) :
    ∀ b j, j ≠ selected b →
      inner ℝ (softRadiusBoundaryTest R p probe (softUnitQuadrature b))
        (softRadiusBoundaryTest R (a j).1 (a j).2.1 (a j).2.2) = 0 := by
  let v := fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2
  let S := Submodule.span ℝ (v '' Set.range selected)
  have member (b : Bool) : softRadiusBoundaryTest R p probe (softUnitQuadrature b) ∈ S := by
    have : v (selected b) ∈ S := Submodule.subset_span ⟨selected b, ⟨b, rfl⟩, rfl⟩
    simpa only [v, hs b] using this
  have plane (c : ℂ) : softRadiusBoundaryTest R p probe c ∈ S := by
    rw [soft_radius_boundary_test_real_decomposition]
    exact S.add_mem (S.smul_mem c.re (member false)) (S.smul_mem c.im (member true))
  intro b j hj
  by_cases hjplane : j ∈ Set.range selected
  · rcases hjplane with ⟨c, rfl⟩
    have cb : c ≠ b := fun he => hj (congrArg selected he)
    rw [hs c]
    have gram := soft_radius_boundary_unit_quadratures (zero_lt_one.trans_le hR) p.2 probe hpj
    cases b <;> cases c
    · exact (cb rfl).elim
    · exact gram.2.2
    · rw [real_inner_comm]
      exact gram.2.2
    · exact (cb rfl).elim
  · have outside (c : ℂ) : v j ≠ softRadiusBoundaryTest R p probe c := by
      intro equal
      apply independent.notMem_span_image hjplane
      change v j ∈ S
      rw [equal]
      exact plane c
    by_cases same : (a j).1.val = p.val
    · by_cases component : (a j).2.1 = probe
      · exact (outside (a j).2.2 (by simp only [v, same, component])).elim
      · simpa only [same] using soft_radius_boundary_different_components R p.2 probe
          (a j).2.1 hpj (Ne.symm component) (softUnitQuadrature b) (a j).2.2
    · by_cases opposite : (a j).1.val = -p.val
      · by_cases component : (a j).2.1 = probe
        · exact (outside (conj (a j).2.2) (by
            simp only [v, opposite, component, soft_radius_boundary_test_reverse])).elim
        · rw [opposite, soft_radius_boundary_test_reverse]
          exact soft_radius_boundary_different_components R p.2 probe (a j).2.1 hpj
            (Ne.symm component) (softUnitQuadrature b) (conj (a j).2.2)
      · have different : p.val ≠ -(a j).1.val := by
          intro he
          apply opposite
          simpa only [neg_neg] using (congrArg (fun k : TorusMode => -k) he).symm
        exact soft_radius_boundary_different_pairs R (Ne.symm same) different probe
          (a j).2.1 (softUnitQuadrature b) (a j).2.2

/-- Each finite collection of actual component tests can be reduced
to an independent family with the same real span and both specified
transverse quadratures retained. This removes only free Gaussian
redundancy, including any longitudinal null coordinates. -/
theorem soft_radius_finite_test_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℝ} (hR : 1 ≤ R) (a : ι → FourierBoundaryPort)
    (p : {p : TorusMode // p ≠ 0}) (probe : Fin 4) (hpj : p.val probe = 0)
    (selected : Bool ↪ ι) (hs : ∀ b, a (selected b) = (p, probe, softUnitQuadrature b)) :
    let v := fun i => softRadiusBoundaryTest R (a i).1 (a i).2.1 (a i).2.2
    ∃ t : Finset ι, (∀ b, selected b ∈ t) ∧
      Submodule.span ℝ (v '' (t : Set ι)) = Submodule.span ℝ (Set.range v) ∧
      LinearIndependent ℝ (fun i : t => v i.val) := by
  classical
  intro v
  have initial : LinearIndepOn ℝ v (Set.range selected) :=
    (linearIndepOn_range_iff selected.injective v).mpr (by
      simpa only [Function.comp_def, v, hs] using
        soft_radius_unit_quadratures_independent hR p.2 probe hpj)
  obtain ⟨b, _, contains, spans, independent⟩ :=
    exists_linearIndepOn_extension initial (Set.subset_univ (Set.range selected))
  let t := b.toFinite.toFinset
  have eq : (t : Set ι) = b := Set.Finite.coe_toFinset _
  refine ⟨t, ?_, ?_, ?_⟩
  · intro c
    exact (Set.Finite.mem_toFinset _).mpr (contains ⟨c, rfl⟩)
  · rw [eq]
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    simpa only [Set.image_univ] using spans
  · rw [← eq] at independent
    exact independent

/-- The fixed electromagnetic-order inverse coefficient is
unchanged in every independent finite Fourier collection containing
the chosen transverse pair. No extra physical orthogonality or
source identity is an assumption of this endpoint. -/
theorem soft_radius_physical_enlargement_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    (electric : ℝ) :
    softRadiusEnlargedTaylorCorrection hR M w hZ η ν d a selected electric =
      softRadiusBoundaryTaylorCorrection hR M w hZ η ν d p probe electric :=
  soft_radius_boundary_enlargement_coefficient hR hd hw hM η field hZ a independent p probe hpj
    selected hs (soft_radius_fourier_enlargement_orthogonal hR a independent p probe hpj selected hs)
    electric

end UV.WilsonSoft
