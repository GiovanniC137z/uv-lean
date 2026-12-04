import UV.CompletionWilsonSoftRadiusPhoton

/-! Boundary regression and connected Wick pairs at the physical radius.

The boundary and visited variables belong to two shared copies of
one ordinary isonormal law. Boundary covariance is independent of
the common depth. Each surviving boundary-to-interval contraction
has the physical transfer at `|k/R|²`; the interval itself retains
its original length and the correct reverse endpoint. These are
unamputated identities, so their boundary covariance factors remain
visible.
-/

noncomputable section
open MeasureTheory Finset Matrix Real Filter Set
open scoped Topology ComplexConjugate RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge
open private UV.WilsonCharge.column_scale from UV.WilsonPhotonBoundaryMode

namespace UV.WilsonSoft

def softRadiusSingleBoundary (R : ℝ) (p : TorusMode) (j : Fin 4) (c : ℂ) : PhotonHilbert :=
  (R : ℝ) • singleBoundary p j c

def softRadiusBoundaryTest (R : ℝ) (p : TorusMode) (j : Fin 4) (c : ℂ) : PhotonHilbert :=
  softRadiusSingleBoundary R p j c + softRadiusSingleBoundary R (-p) j (conj c)

def softRadiusBoundaryCovariance (R : ℝ) (p : TorusMode) (i j : Fin 4) : ℝ :=
  R ^ 2 * (wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p) /
    (2 * modeEnergy p))

theorem soft_radius_boundary_test_scale (R : ℝ) (p : TorusMode) (j : Fin 4) (c : ℂ) :
    softRadiusBoundaryTest R p j c = (R : ℝ) • boundaryFourierTest p j c := by
  simp only [softRadiusBoundaryTest, softRadiusSingleBoundary, boundaryFourierTest, smul_add]

theorem soft_radius_energy_neg (R : ℝ) (p : TorusMode) :
    softRadiusEnergy R (-p) = softRadiusEnergy R p := by
  simp only [softRadiusEnergy, mode_energy_neg]

theorem soft_radius_boundary_covariance_apply {R : ℝ} (hR : 0 < R)
    {p : TorusMode} (hp : p ≠ 0) (i j : Fin 4) :
    softRadiusBoundaryCovariance R p i j =
      wilsonTransverseEntry (osAxis i) (osAxis j) (softRadiusMomentum R p) /
        (2 * softRadiusEnergy R p) := by
  rw [soft_radius_transverse_entry hR]
  dsimp only [softRadiusBoundaryCovariance, softRadiusEnergy]
  field_simp [hR.ne', (mode_energy_pos hp).ne']

theorem soft_radius_boundary_regression {R : ℝ} (hR : 1 ≤ R)
    (L : VisitDepth) {p : TorusMode} (hp : p ≠ 0) :
    boundaryRegression (softRadiusDepth hR L) (modeEnergy p) =
      boundaryRegression L (softRadiusEnergy R p) := by
  rw [boundaryRegression, boundaryRegression, soft_radius_boundary_transfer hR L hp,
    soft_radius_visit_factor hR L hp]

theorem soft_radius_boundary_complement {R : ℝ} (hR : 1 ≤ R)
    (L : VisitDepth) {p : TorusMode} (hp : p ≠ 0) :
    boundaryComplement (softRadiusDepth hR L) (modeEnergy p) =
      boundaryComplement L (softRadiusEnergy R p) := by
  rw [boundaryComplement, boundaryComplement, soft_radius_boundary_regression hR L hp]

theorem soft_radius_boundary_gram {R : ℝ} (hR : 1 ≤ R) (L : VisitDepth)
    (a b : FourierBoundaryPort) :
    (boundaryRegression L (softRadiusEnergy R a.1) * boundaryRegression L (softRadiusEnergy R b.1) +
      boundaryComplement L (softRadiusEnergy R a.1) * boundaryComplement L (softRadiusEnergy R b.1)) *
      inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
        (softRadiusBoundaryTest R b.1 b.2.1 b.2.2) =
      inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
        (softRadiusBoundaryTest R b.1 b.2.1 b.2.2) := by
  rw [← soft_radius_boundary_regression hR L a.1.2, ← soft_radius_boundary_regression hR L b.1.2,
    ← soft_radius_boundary_complement hR L a.1.2, ← soft_radius_boundary_complement hR L b.1.2]
  simp only [soft_radius_boundary_test_scale, real_inner_smul_left, real_inner_smul_right]
  have h := boundary_gram_at_return (softRadiusDepth hR L) (p := a.1) (q := b.1)
    a.1.2 a.2.1 b.2.1 a.2.2 b.2.2
  linear_combination R ^ 2 * h

/-- A single physical boundary mode contracts with the actual physical
interval feature. Its covariance factor has not been amputated. -/
theorem soft_radius_single_boundary_interval {R : ℝ} (hR : 1 ≤ R)
    {p : TorusMode} (hp : p ≠ 0) (i j : Fin 4) (c : ℂ)
    (L : VisitDepth) (h : HopLength) (x : Torus) :
    boundaryRegression L (softRadiusEnergy R p) *
      inner ℝ (softRadiusSingleBoundary R p i c) (softRadiusPhotonFeature hR (j, L, h, x)) =
      (conj c * softRadiusSegment R p j h x *
        ((wilsonBoundaryTransfer L (softRadiusEnergy R p) *
          softRadiusBoundaryCovariance R p i j : ℝ) : ℂ)).re := by
  let z := modeEnergy p
  let zR := softRadiusEnergy R p
  let D := wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p) / (2 * z)
  have hzR : 0 < zR := div_pos (mode_energy_pos hp)
    (sq_pos_of_pos (zero_lt_one.trans_le hR))
  have hreg := (boundary_regression_law L hzR).2.2.2.2.2
  rw [softRadiusSingleBoundary, real_inner_smul_left, singleBoundary,
    lp.inner_single_left (𝕜 := ℝ), real_inner_eq_re_inner ℂ,
    soft_radius_photon_feature_mode, if_neg hp, softRadiusRootColumn,
    UV.WilsonCharge.column_scale]
  simp only [inner_smul_left, inner_smul_right,
    visit_root_column_gram (show (0 : ℝ) ≤ 0 by norm_num)]
  rw [show wilsonVisitedMatrix 0 p i j = (D : ℂ) by
    simp [wilsonVisitedMatrix, wilsonVisitFactor, D, z, modeEnergy]]
  rw [soft_radius_visit_factor hR L hp]
  rw [RCLike.re_to_complex]
  rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul]
  congr 1
  have hr := congrArg Complex.ofReal hreg
  push_cast at hr
  rw [show softRadiusBoundaryCovariance R p i j = R ^ 2 * D by rfl]
  push_cast
  change _ = conj c * softRadiusSegment R p j h x *
    ((wilsonBoundaryTransfer L zR : ℂ) * ((R : ℂ) ^ 2 * (D : ℂ)))
  linear_combination conj c * softRadiusSegment R p j h x * (R : ℂ) ^ 2 * (D : ℂ) * hr

def softRadiusOrientedSlot (R : ℝ) (g : WilsonGeometry) (u : IntervalPort) : IntervalSlot :=
  (u.1, g.1, g.2 u.1,
    if u.2.1 then u.2.2 else u.2.2 - wilsonAxisDisplacement u.1 ((g.2 u.1 : ℝ) / R))

def softRadiusPortVector {R : ℝ} (hR : 1 ≤ R) (g : WilsonGeometry) :
    BoundaryIntervalPort → PhotonHilbert
  | .inl u => softRadiusPhotonFeature hR (softRadiusOrientedSlot R g u)
  | .inr a => softRadiusBoundaryTest R a.1 a.2.1 a.2.2

def softRadiusPortRegression (R : ℝ) (g : WilsonGeometry) : BoundaryIntervalPort → ℝ
  | .inl u => portSign u.2.1
  | .inr a => boundaryRegression g.1 (softRadiusEnergy R a.1)

def softRadiusPortComplement (R : ℝ) (g : WilsonGeometry) : BoundaryIntervalPort → ℝ
  | .inl _ => 0
  | .inr a => boundaryComplement g.1 (softRadiusEnergy R a.1)

def softRadiusJointReadout (R : ℝ) (Z : IntervalSlot → PhotonSample → ℝ)
    (g : WilsonGeometry) (z : PhotonSample × PhotonSample) : BoundaryIntervalPort → ℝ
  | .inl u => portSign u.2.1 * Z (softRadiusOrientedSlot R g u) z.1
  | .inr a => boundaryReadout g.1 (softRadiusEnergy R a.1)
      (softRadiusBoundaryTest R a.1 a.2.1 a.2.2) z.1 z.2

def softRadiusJointCovariance {R : ℝ} (hR : 1 ≤ R) (g : WilsonGeometry)
    (a b : BoundaryIntervalPort) : ℝ :=
  (softRadiusPortRegression R g a * softRadiusPortRegression R g b +
    softRadiusPortComplement R g a * softRadiusPortComplement R g b) *
      inner ℝ (softRadiusPortVector hR g a) (softRadiusPortVector hR g b)

theorem soft_radius_joint_boundary_covariance {R : ℝ} (hR : 1 ≤ R) (g : WilsonGeometry)
    (a b : FourierBoundaryPort) :
    softRadiusJointCovariance hR g (.inr a) (.inr b) =
      inner ℝ (softRadiusBoundaryTest R a.1 a.2.1 a.2.2)
        (softRadiusBoundaryTest R b.1 b.2.1 b.2.2) :=
  soft_radius_boundary_gram hR g.1 a b

def softRadiusBareBoundaryMode (R : ℝ) (g : WilsonGeometry)
    (p : TorusMode) (j : Fin 4) (c : ℂ) (u : IntervalPort) : ℝ :=
  let t := softRadiusOrientedSlot R g u
  (conj c * softRadiusSegment R p u.1 t.2.2.1 t.2.2.2 *
    (softRadiusBoundaryCovariance R p j u.1 : ℂ)).re

def softRadiusBareBoundaryInterval (R : ℝ) (g : WilsonGeometry)
    (a : FourierBoundaryPort) (u : IntervalPort) : ℝ :=
  portSign u.2.1 * (softRadiusBareBoundaryMode R g a.1 a.2.1 a.2.2 u +
    softRadiusBareBoundaryMode R g (-a.1) a.2.1 (conj a.2.2) u)

theorem soft_radius_joint_mixed_covariance {R : ℝ} (hR : 1 ≤ R) (g : WilsonGeometry)
    (a : FourierBoundaryPort) (u : IntervalPort) :
    softRadiusJointCovariance hR g (.inr a) (.inl u) =
      wilsonBoundaryTransfer g.1 (softRadiusEnergy R a.1) *
        softRadiusBareBoundaryInterval R g a u := by
  let t := softRadiusOrientedSlot R g u
  have per (p : TorusMode) (hp : p ≠ 0) (c : ℂ) :
      boundaryRegression g.1 (softRadiusEnergy R p) *
          inner ℝ (softRadiusSingleBoundary R p a.2.1 c) (softRadiusPhotonFeature hR t) =
        wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) *
          softRadiusBareBoundaryMode R g p a.2.1 c u := by
    change _ * inner ℝ _ (softRadiusPhotonFeature hR (u.1, g.1, g.2 u.1, t.2.2.2)) = _
    rw [soft_radius_single_boundary_interval hR hp a.2.1 u.1 c g.1 (g.2 u.1) t.2.2.2]
    unfold softRadiusBareBoundaryMode
    dsimp only [t, softRadiusOrientedSlot]
    rw [← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  have hp := per a.1 a.1.2 a.2.2
  have hn := per (-a.1) (neg_ne_zero.mpr a.1.2) (conj a.2.2)
  rw [soft_radius_energy_neg] at hn
  simp only [softRadiusJointCovariance, softRadiusPortRegression, softRadiusPortComplement,
    softRadiusPortVector, softRadiusBoundaryTest, mul_zero, add_zero, inner_add_left,
    softRadiusBareBoundaryInterval]
  linear_combination portSign u.2.1 * hp + portSign u.2.1 * hn

/-- Every finite positional product belongs to the same Gaussian
law, including repeated intervals and boundary quadratures. -/
theorem soft_radius_boundary_interval_wick {R : ℝ} (hR : 1 ≤ R)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z) (g : WilsonGeometry) {n : ℕ}
    (ports : Fin n → BoundaryIntervalPort) :
    Integrable (fun z => ∏ i, softRadiusJointReadout R Z g z (ports i)) (ν.prod ν) ∧
      (∫ z, ∏ i, softRadiusJointReadout R Z g z (ports i) ∂ν.prod ν) =
        ((wilsonWickPartnerLists n).map (CurvatureWick.matchingWeight
          (fun i j => softRadiusJointCovariance hR g (ports i) (ports j)))).sum := by
  let oldZ := fun (t : IntervalSlot) (z : PhotonSample) => z (photonFeature t)
  have oldField : IsIntervalField ν oldZ := ⟨field.1, fun _ => Filter.EventuallyEq.rfl⟩
  let a := softRadiusPortVector hR g ∘ ports
  let r := softRadiusPortRegression R g ∘ ports
  let b := softRadiusPortComplement R g ∘ ports
  let F := fun (z : PhotonSample × PhotonSample) i => r i * z.1 (a i) + b i * z.2 (a i)
  have per (i) : (fun z => softRadiusJointReadout R Z g z (ports i)) =ᵐ[ν.prod ν]
      (fun z => F z i) := by
    cases h : ports i with
    | inl u =>
      have hz := (measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae
        (field.2 (softRadiusOrientedSlot R g u))
      filter_upwards [hz] with z he
      simp only [F, r, b, a, Function.comp_apply, h, softRadiusJointReadout,
        softRadiusPortRegression, softRadiusPortComplement, softRadiusPortVector,
        zero_mul, add_zero, he]
    | inr u =>
      simp [F, r, b, a, Function.comp_apply, h, softRadiusJointReadout,
        softRadiusPortRegression, softRadiusPortComplement, softRadiusPortVector, boundaryReadout]
  have eq := ae_all_iff.mpr per
  have product : (fun z => ∏ i, softRadiusJointReadout R Z g z (ports i)) =ᵐ[ν.prod ν]
      (fun z => ∏ i, F z i) := eq.mono (fun z h => prod_congr rfl (fun i _ => h i))
  have wk := two_copy_wick oldField a a r b
  have K : (fun i j => r i * r j * inner ℝ (a i) (a j) + b i * b j * inner ℝ (a i) (a j)) =
      (fun i j => softRadiusJointCovariance hR g (ports i) (ports j)) := by
    funext i j
    exact (add_mul _ _ _).symm
  exact ⟨wk.1.congr product.symm, (integral_congr_ae product).trans (K ▸ wk.2)⟩

/-- The actual physical-radius vacuum subtraction cancels just the
internal pairing. Both boundary-to-interval pairings survive with
their physical transfer factors. -/
theorem soft_radius_connected_boundary_pair {R : ℝ} (hR : 1 ≤ R)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z) (g : WilsonGeometry)
    (a b : FourierBoundaryPort) (u v : IntervalPort) :
    let F := fun z =>
      (softRadiusJointReadout R Z g z (.inr a) * softRadiusJointReadout R Z g z (.inr b) -
        softRadiusJointCovariance hR g (.inr a) (.inr b)) *
      (softRadiusJointReadout R Z g z (.inl u) * softRadiusJointReadout R Z g z (.inl v))
    Integrable F (ν.prod ν) ∧ (∫ z, F z ∂ν.prod ν) =
      (wilsonBoundaryTransfer g.1 (softRadiusEnergy R a.1) *
        wilsonBoundaryTransfer g.1 (softRadiusEnergy R b.1)) *
      (softRadiusBareBoundaryInterval R g a u * softRadiusBareBoundaryInterval R g b v +
        softRadiusBareBoundaryInterval R g a v * softRadiusBareBoundaryInterval R g b u) := by
  intro F
  have lists₂ : wilsonWickPartnerLists 2 = [[(0, 1)]] := by decide
  have lists₄ : wilsonWickPartnerLists 4 =
      [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]] := by decide
  have h₄ := soft_radius_boundary_interval_wick hR field g ![.inr a, .inr b, .inl u, .inl v]
  have h₂ := soft_radius_boundary_interval_wick hR field g ![.inl u, .inl v]
  simp [Fin.prod_univ_succ, lists₂, lists₄, CurvatureWick.matchingWeight] at h₄ h₂
  have he : F = fun z =>
      softRadiusJointReadout R Z g z (.inr a) *
        (softRadiusJointReadout R Z g z (.inr b) *
          (softRadiusJointReadout R Z g z (.inl u) * softRadiusJointReadout R Z g z (.inl v))) -
      softRadiusJointCovariance hR g (.inr a) (.inr b) *
        (softRadiusJointReadout R Z g z (.inl u) * softRadiusJointReadout R Z g z (.inl v)) := by
    funext z
    dsimp only [F]
    ring
  rw [he]
  refine ⟨h₄.1.sub (h₂.1.const_mul _), ?_⟩
  rw [integral_sub h₄.1 (h₂.1.const_mul _), integral_const_mul, h₄.2, h₂.2]
  simp only [soft_radius_joint_mixed_covariance]
  ring

end UV.WilsonSoft
