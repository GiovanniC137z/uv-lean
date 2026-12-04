import UV.CompletionWilsonSoftRadiusBoundary

/-! Actual transverse boundary amputation at every physical radius.

The inverse boundary covariance is computed from the same Gaussian
Fourier tests. Multiplying a mixed covariance by this inverse leaves
the physical signed interval integral of the transverse real plane
wave and its common return transfer. Both Hermitian Fourier modes
are retained, including the cosine/sine normalization.
-/

noncomputable section
open MeasureTheory Matrix Finset Filter Set
open scoped ComplexConjugate RealInnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_transverse_coordinate_row {p : TorusMode} (j : Fin 4) (hj : p j = 0)
    (k : Fin 4) :
    wilsonTransverseEntry (osAxis j) (osAxis k) (wilsonIntegerMomentum p) =
      if j = k then 1 else 0 := by
  simp only [wilsonTransverseEntry, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, inner_sub_right, real_inner_smul_right]
  by_cases h : j = k
  · subst k
    simp [osAxis, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      wilsonIntegerMomentum, hj]
  · simp [osAxis, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      wilsonIntegerMomentum, hj, h, Ne.symm h]

theorem soft_radius_segment_transverse {R : ℝ} (hR : 0 < R) {p : TorusMode}
    (j : Fin 4) (hj : p j = 0) (h : ℝ) (x : Torus) :
    softRadiusSegment R p j h x = (h : ℂ) * torusCharacter p x := by
  simp only [softRadiusSegment, segmentCharacter, hj, wilson_segment_zero, Complex.ofReal_div]
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hRc]

theorem soft_transverse_character_reverse {p : TorusMode} (j : Fin 4) (hj : p j = 0)
    (h : ℝ) (x : Torus) :
    torusCharacter p (x - wilsonAxisDisplacement j h) = torusCharacter p x := by
  rw [sub_eq_add_neg, ← axis_displacement_neg, wilson_torus_character_shift, hj]
  simp

theorem soft_radius_transverse_boundary_entry {R : ℝ} (hR : 0 < R)
    {p : TorusMode} (hp : p ≠ 0) (j : Fin 4) (hj : p j = 0) (k : Fin 4) :
    softRadiusBoundaryCovariance R p j k =
      (if j = k then 1 else 0) / (2 * softRadiusEnergy R p) := by
  rw [soft_radius_boundary_covariance_apply hR hp, soft_radius_transverse_entry hR,
    soft_transverse_coordinate_row j hj]

/-- The covariance of two actual transverse real quadratures. The
factor two from the opposite Fourier mode is included. -/
theorem soft_radius_boundary_transverse_gram {R : ℝ} (hR : 0 < R)
    {p : TorusMode} (hp : p ≠ 0) (j : Fin 4) (hj : p j = 0) (a b : ℂ) :
    inner ℝ (softRadiusBoundaryTest R p j a) (softRadiusBoundaryTest R p j b) =
      (conj a * b).re / softRadiusEnergy R p := by
  have hn : p ≠ -p := by
    intro he
    apply hp
    funext k
    have hk := congrFun he k
    change p k = -(p k) at hk
    change p k = 0
    omega
  have hnj : (-p) j = 0 := by simp [hj]
  simp only [soft_radius_boundary_test_scale, real_inner_smul_left, real_inner_smul_right,
    boundaryFourierTest, inner_add_left, inner_add_right,
    single_boundary_orthogonal p (-p) hn,
    single_boundary_orthogonal (-p) p (Ne.symm hn), add_zero, zero_add,
    single_boundary_gram, soft_transverse_coordinate_row j hj j,
    soft_transverse_coordinate_row j hnj j, if_true, mode_energy_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_conj, mul_zero, sub_zero,
    softRadiusEnergy]
  field_simp [hR.ne', (mode_energy_pos hp).ne']
  ring

theorem soft_radius_boundary_unit_quadratures {R : ℝ} (hR : 0 < R)
    {p : TorusMode} (hp : p ≠ 0) (j : Fin 4) (hj : p j = 0) :
    inner ℝ (softRadiusBoundaryTest R p j 1) (softRadiusBoundaryTest R p j 1) =
        (softRadiusEnergy R p)⁻¹ ∧
      inner ℝ (softRadiusBoundaryTest R p j Complex.I) (softRadiusBoundaryTest R p j Complex.I) =
        (softRadiusEnergy R p)⁻¹ ∧
      inner ℝ (softRadiusBoundaryTest R p j 1) (softRadiusBoundaryTest R p j Complex.I) = 0 := by
  simp only [soft_radius_boundary_transverse_gram hR hp j hj]
  norm_num [one_div]

def softTransverseIntervalQuadrature (g : WilsonGeometry) (p : TorusMode)
    (j : Fin 4) (c : ℂ) (u : IntervalPort) : ℝ :=
  if u.1 = j then portSign u.2.1 * (g.2 j : ℝ) * (conj c * torusCharacter p u.2.2).re else 0

/-- The amputated quadrature is the literal physical line integral,
with the signed endpoint and the original length. -/
theorem soft_transverse_interval_quadrature (R : ℝ) {p : TorusMode}
    (j : Fin 4) (hj : p j = 0) (c : ℂ) (g : WilsonGeometry) (u : IntervalPort) :
    (∫ t in (0 : ℝ)..(portSign u.2.1 * (g.2 u.1 : ℝ)),
      if u.1 = j then
        (conj c * torusCharacter p (u.2.2 + wilsonAxisDisplacement u.1 (t / R))).re
      else 0) = softTransverseIntervalQuadrature g p j c u := by
  by_cases hu : u.1 = j
  · simp only [hu, if_true, soft_transverse_character_shift p j hj R,
      softTransverseIntervalQuadrature, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  · simp [hu, softTransverseIntervalQuadrature]

/-- The inverse of the computed boundary covariance removes both
Fourier covariance factors and leaves the original signed length. -/
theorem soft_radius_bare_interval_amputation {R : ℝ} (hR : 1 ≤ R)
    {p : TorusMode} (hp : p ≠ 0) (j : Fin 4) (hj : p j = 0)
    (c : ℂ) (g : WilsonGeometry) (u : IntervalPort) :
    softRadiusEnergy R p *
        softRadiusBareBoundaryInterval R g (⟨p, hp⟩, j, c) u =
      softTransverseIntervalQuadrature g p j c u := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hz : 0 < softRadiusEnergy R p := div_pos (mode_energy_pos hp) (sq_pos_of_pos hRpos)
  have hnj : (-p) j = 0 := by simp [hj]
  by_cases hu : u.1 = j
  · have hx : torusCharacter p (softRadiusOrientedSlot R g u).2.2.2 = torusCharacter p u.2.2 := by
      dsimp only [softRadiusOrientedSlot]
      cases hb : u.2.1
      · simpa only [hb, if_false, hu] using
          soft_transverse_character_reverse j hj ((g.2 j : ℝ) / R) u.2.2
      · simp only [if_true]
    have hxn : torusCharacter (-p) (softRadiusOrientedSlot R g u).2.2.2 = torusCharacter (-p) u.2.2 := by
      dsimp only [softRadiusOrientedSlot]
      cases hb : u.2.1
      · simpa only [hb, if_false, hu] using
          soft_transverse_character_reverse j hnj ((g.2 j : ℝ) / R) u.2.2
      · simp only [if_true]
    simp only [softRadiusBareBoundaryInterval, softRadiusBareBoundaryMode,
      softTransverseIntervalQuadrature, if_pos hu]
    simp only [hu, soft_radius_segment_transverse hRpos j hj,
      soft_radius_segment_transverse hRpos j hnj, hx, hxn,
      soft_radius_transverse_boundary_entry hRpos hp j hj j,
      soft_radius_transverse_boundary_entry hRpos (neg_ne_zero.mpr hp) j hnj j,
      if_true, soft_radius_energy_neg, UV.ContinueCurvatureModes.torusCharacter_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.conj_conj, mul_zero, zero_mul, sub_zero, add_zero]
    have hlen : (softRadiusOrientedSlot R g u).2.2.1 = g.2 j := by
      change g.2 u.1 = g.2 j
      rw [hu]
    rw [hlen]
    field_simp [hz.ne']
    ring
  · have hju : j ≠ u.1 := Ne.symm hu
    simp only [softRadiusBareBoundaryInterval, softRadiusBareBoundaryMode,
      softTransverseIntervalQuadrature, if_neg hu,
      soft_radius_transverse_boundary_entry hRpos hp j hj u.1,
      soft_radius_transverse_boundary_entry hRpos (neg_ne_zero.mpr hp) j hnj u.1,
      if_neg hju, zero_div, Complex.ofReal_zero, mul_zero, Complex.zero_re, add_zero]

/-- Boundary amputation at the actual physical momentum leaves only
the common return transfer multiplying the deterministic Wilson
interval readout of that transverse plane-wave quadrature. -/
theorem soft_radius_mixed_interval_amputation {R : ℝ} (hR : 1 ≤ R)
    {p : TorusMode} (hp : p ≠ 0) (j : Fin 4) (hj : p j = 0)
    (c : ℂ) (g : WilsonGeometry) (u : IntervalPort) :
    softRadiusEnergy R p * softRadiusJointCovariance hR g (.inr (⟨p, hp⟩, j, c)) (.inl u) =
      wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) *
        softTransverseIntervalQuadrature g p j c u := by
  rw [soft_radius_joint_mixed_covariance]
  calc
    _ = wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) *
        (softRadiusEnergy R p * softRadiusBareBoundaryInterval R g (⟨p, hp⟩, j, c) u) := by ring
    _ = _ := by rw [soft_radius_bare_interval_amputation hR hp j hj]

/-- Two amputated boundary legs have precisely the square of the
physical transfer. The two mixed pairings are both retained. -/
theorem soft_radius_connected_amputated_pair {R : ℝ} (hR : 1 ≤ R)
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν] {Z : IntervalSlot → PhotonSample → ℝ}
    (field : IsRadiusIntervalField hR ν Z) {p : TorusMode} (hp : p ≠ 0)
    (j : Fin 4) (hj : p j = 0) (a b : ℂ) (g : WilsonGeometry) (u v : IntervalPort) :
    let A : FourierBoundaryPort := (⟨p, hp⟩, j, a)
    let B : FourierBoundaryPort := (⟨p, hp⟩, j, b)
    softRadiusEnergy R p ^ 2 *
      (∫ z, (softRadiusJointReadout R Z g z (.inr A) * softRadiusJointReadout R Z g z (.inr B) -
          softRadiusJointCovariance hR g (.inr A) (.inr B)) *
        (softRadiusJointReadout R Z g z (.inl u) * softRadiusJointReadout R Z g z (.inl v)) ∂ν.prod ν) =
      wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
        (softTransverseIntervalQuadrature g p j a u * softTransverseIntervalQuadrature g p j b v +
          softTransverseIntervalQuadrature g p j a v * softTransverseIntervalQuadrature g p j b u) := by
  intro A B
  rw [(soft_radius_connected_boundary_pair hR field g A B u v).2]
  change softRadiusEnergy R p ^ 2 *
      ((wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) *
        wilsonBoundaryTransfer g.1 (softRadiusEnergy R p)) * _) = _
  calc
    _ = wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2 *
      ((softRadiusEnergy R p * softRadiusBareBoundaryInterval R g A u) *
          (softRadiusEnergy R p * softRadiusBareBoundaryInterval R g B v) +
        (softRadiusEnergy R p * softRadiusBareBoundaryInterval R g A v) *
          (softRadiusEnergy R p * softRadiusBareBoundaryInterval R g B u)) := by ring
    _ = _ := by simp only [A, B, soft_radius_bare_interval_amputation hR hp j hj]

end UV.WilsonSoft
