import UV.CompletionWilsonSoftIntegratedPairing

/-! The ordinary Wilson photon source on a torus of physical radius `R`.

Coordinates remain on the reference Haar probability space, so a
physical translation by `h` is `h/R` in these coordinates. The
physical Fourier momentum is `k/R`, and its photon matrix is the
literal transverse covariance `Π(k/R) Φ(L |k/R|²)/(2 |k/R|²)`.
The length `h` itself remains in the original units.

Short reference-coordinate intervals are constructed as four existing
Hilbert features with lengths in `[1,2]`. This is an equality of
their Fourier interval integrals and keeps the common Gaussian
sample and depth. It avoids postulating a new short-interval law or
using a different photon regulator. The physical-volume density in
the charged trace remains the separate `V_R` normalization.
-/

noncomputable section
open MeasureTheory Finset Filter Set Matrix Real
open scoped Topology ComplexConjugate InnerProductSpace
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

theorem soft_axis_displacement_add (j : Fin 4) (a b : ℝ) :
    wilsonAxisDisplacement j (a + b) =
      wilsonAxisDisplacement j a + wilsonAxisDisplacement j b := by
  have h := axis_displacement_sub j (a + b) b
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem soft_segment_add (p : TorusMode) (j : Fin 4) (a b : ℝ) (x : Torus) :
    segmentCharacter p j (a + b) x = segmentCharacter p j a x +
      segmentCharacter p j b (x + wilsonAxisDisplacement j a) := by
  let f := fun t : ℝ => torusCharacter p (x + wilsonAxisDisplacement j t)
  have hc : Continuous f := by
    apply (torusCharacter p).continuous.comp
    apply continuous_const.add
    apply continuous_pi
    intro i
    by_cases hi : j = i
    · subst i
      simpa [wilsonAxisDisplacement] using
        (continuous_quotient_mk' : Continuous (fun t : ℝ => (t : AddCircle (2 * π))))
    · simp [wilsonAxisDisplacement, Pi.single_eq_of_ne (Ne.symm hi)]
      exact continuous_const
  have shift (t : ℝ) :
      torusCharacter p ((x + wilsonAxisDisplacement j a) + wilsonAxisDisplacement j t) =
        f (t + a) := by
    dsimp only [f]
    rw [soft_axis_displacement_add]
    congr 1
    abel
  simp only [segment_character_integral, shift]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm b a, f] using
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (a + b))).symm

/-- A short segment is assembled from allowed segments without
changing its Fourier integral or its starting point. -/
theorem soft_segment_short_decomposition (p : TorusMode) (j : Fin 4) (l : ℝ) (x : Torus) :
    (segmentCharacter p j (1 + l / 2) x -
      segmentCharacter p j 1 (x + wilsonAxisDisplacement j (l / 2))) +
      segmentCharacter p j (1 + l / 2) (x + wilsonAxisDisplacement j (l / 2)) -
      segmentCharacter p j 1 (x + wilsonAxisDisplacement j l) =
        segmentCharacter p j l x := by
  have h₁ := soft_segment_add p j (l / 2) 1 x
  have h₂ := soft_segment_add p j (l / 2) 1 (x + wilsonAxisDisplacement j (l / 2))
  have h₃ := soft_segment_add p j (l / 2) (l / 2) x
  have hx : (x + wilsonAxisDisplacement j (l / 2)) + wilsonAxisDisplacement j (l / 2) =
      x + wilsonAxisDisplacement j l := by
    rw [add_assoc, ← soft_axis_displacement_add, show l / 2 + l / 2 = l by ring]
  rw [show l / 2 + 1 = 1 + l / 2 by ring] at h₁ h₂
  rw [hx] at h₂
  rw [show l / 2 + l / 2 = l by ring] at h₃
  linear_combination h₁ + h₂ - h₃

def softRadiusDepth {R : ℝ} (hR : 1 ≤ R) (L : VisitDepth) : VisitDepth :=
  ⟨(L : ℝ) / R ^ 2, div_pos L.2 (sq_pos_of_pos (zero_lt_one.trans_le hR))⟩

def softRadiusHalfLength {R : ℝ} (hR : 1 ≤ R) (h : HopLength) : HopLength :=
  ⟨1 + ((h : ℝ) / R) / 2, by
    have hpos : 0 < R := zero_lt_one.trans_le hR
    have hh : 0 ≤ (h : ℝ) := zero_le_one.trans h.2.1
    have upper : (h : ℝ) / R ≤ 2 :=
      (div_le_iff₀ hpos).mpr (h.2.2.trans (by linarith))
    constructor
    · linarith [div_nonneg hh hpos.le]
    · linarith⟩

def softRadiusAuxSlot {R : ℝ} (hR : 1 ≤ R) (t : IntervalSlot) (long : Bool) (n : ℕ) : IntervalSlot :=
  (t.1, softRadiusDepth hR t.2.1,
    (if long then softRadiusHalfLength hR t.2.2.1 else ⟨1, le_rfl, by norm_num⟩),
    t.2.2.2 + wilsonAxisDisplacement t.1 ((n : ℝ) * (((t.2.2.1 : ℝ) / R) / 2)))

def softRadiusPhotonFeature {R : ℝ} (hR : 1 ≤ R) (t : IntervalSlot) : PhotonHilbert :=
  (R ^ 2 : ℝ) •
    ((photonFeature (softRadiusAuxSlot hR t true 0) -
        photonFeature (softRadiusAuxSlot hR t false 1)) +
      photonFeature (softRadiusAuxSlot hR t true 1) -
        photonFeature (softRadiusAuxSlot hR t false 2))

def softRadiusSegment (R : ℝ) (p : TorusMode) (j : Fin 4) (h : ℝ) (x : Torus) : ℂ :=
  (R : ℂ) * segmentCharacter p j (h / R) x

/-- This is the actual line integral along a segment of physical
length `h`, expressed in reference coordinates. -/
theorem soft_radius_segment_integral {R : ℝ} (hR : 0 < R)
    (p : TorusMode) (j : Fin 4) (h : ℝ) (x : Torus) :
    softRadiusSegment R p j h x =
      ∫ t in (0 : ℝ)..h, torusCharacter p (x + wilsonAxisDisplacement j (t / R)) := by
  rw [softRadiusSegment, segment_character_integral]
  simpa only [zero_div, Complex.real_smul] using
    (intervalIntegral.integral_comp_div (a := 0) (b := h)
      (fun t : ℝ => torusCharacter p (x + wilsonAxisDisplacement j t)) hR.ne').symm

def softRadiusRootColumn {R : ℝ} (hR : 1 ≤ R) (L : VisitDepth)
    (p : TorusMode) (j : Fin 4) : PhotonFiber :=
  (R : ℂ) • visitRootColumn (softRadiusDepth hR L) p j

/-- Exact Fourier coefficients of the constructed physical feature.
The two radius factors belong respectively to the photon covariance
square root and to the physical interval integral. -/
theorem soft_radius_photon_feature_mode {R : ℝ} (hR : 1 ≤ R)
    (t : IntervalSlot) (p : TorusMode) :
    softRadiusPhotonFeature hR t p =
      if p = 0 then 0 else
        softRadiusSegment R p t.1 t.2.2.1 t.2.2.2 •
          softRadiusRootColumn hR t.2.1 p t.1 := by
  change (R ^ 2 : ℝ) •
    ((photonMode (softRadiusAuxSlot hR t true 0) p -
        photonMode (softRadiusAuxSlot hR t false 1) p) +
      photonMode (softRadiusAuxSlot hR t true 1) p -
        photonMode (softRadiusAuxSlot hR t false 2) p) = _
  by_cases hp : p = 0
  · subst p
    simp [photonMode]
  rw [if_neg hp]
  simp only [photonMode, if_neg hp, softRadiusAuxSlot, softRadiusHalfLength,
    Bool.false_eq_true, if_false, if_true, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat]
  have hzero : wilsonAxisDisplacement t.1 0 = 0 := by simp [wilsonAxisDisplacement]
  rw [hzero, add_zero]
  simp only [← sub_smul, ← add_smul]
  rw [show (2 : ℝ) * (((t.2.2.1 : ℝ) / R) / 2) = (t.2.2.1 : ℝ) / R by ring,
    soft_segment_short_decomposition]
  rw [softRadiusSegment, softRadiusRootColumn, smul_smul, ← smul_assoc]
  congr 1
  simp only [Complex.real_smul, Complex.ofReal_pow]
  ring

theorem soft_radius_one_feature (t : IntervalSlot) :
    softRadiusPhotonFeature (R := 1) le_rfl t = photonFeature t := by
  apply lp.ext
  funext p
  rw [soft_radius_photon_feature_mode]
  change (if p = 0 then 0 else _) = photonMode t p
  by_cases hp : p = 0
  · simp [hp, photonMode]
  simp only [photonMode, if_neg hp, softRadiusSegment, softRadiusRootColumn,
    softRadiusDepth, one_pow, div_one, Complex.ofReal_one, one_mul, one_smul]

theorem soft_radius_aux_measurable {R : ℝ} (hR : 1 ≤ R) (long : Bool) (n : ℕ) :
    Measurable (fun t : IntervalSlot => softRadiusAuxSlot hR t long n) := by
  have hd : Measurable (fun t : IntervalSlot => softRadiusDepth hR t.2.1) := by
    apply Measurable.subtype_mk
    change Measurable (fun t : IntervalSlot => (t.2.1 : ℝ) / R ^ 2)
    fun_prop
  have hh : Measurable (fun t : IntervalSlot =>
      if long then softRadiusHalfLength hR t.2.2.1 else (⟨1, le_rfl, by norm_num⟩ : HopLength)) := by
    cases long
    · exact measurable_const
    · apply Measurable.subtype_mk
      change Measurable (fun t : IntervalSlot => 1 + ((t.2.2.1 : ℝ) / R) / 2)
      fun_prop
  have ha : Measurable (fun t : IntervalSlot =>
      wilsonAxisDisplacement t.1 ((n : ℝ) * (((t.2.2.1 : ℝ) / R) / 2))) := by
    apply measurable_from_prod_countable_right
    intro j
    exact (axis_measurable j).comp (by fun_prop)
  exact measurable_fst.prodMk (hd.prodMk (hh.prodMk (measurable_snd.snd.snd.add ha)))

theorem soft_radius_photon_feature_strong {R : ℝ} (hR : 1 ≤ R) :
    StronglyMeasurable (softRadiusPhotonFeature hR) := by
  exact ((((photon_feature_strong.comp_measurable (soft_radius_aux_measurable hR true 0)).sub
    (photon_feature_strong.comp_measurable (soft_radius_aux_measurable hR false 1))).add
      (photon_feature_strong.comp_measurable (soft_radius_aux_measurable hR true 1))).sub
        (photon_feature_strong.comp_measurable (soft_radius_aux_measurable hR false 2))).const_smul (R ^ 2 : ℝ)

def softRadiusMomentum (R : ℝ) (p : TorusMode) : OSFourSpace :=
  R⁻¹ • wilsonIntegerMomentum p

def softRadiusEnergy (R : ℝ) (p : TorusMode) : ℝ := modeEnergy p / R ^ 2

theorem soft_radius_energy_norm {R : ℝ} (hR : 0 < R) (p : TorusMode) :
    softRadiusEnergy R p = ‖softRadiusMomentum R p‖ ^ 2 := by
  rw [softRadiusMomentum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow]
  simp only [softRadiusEnergy, modeEnergy, inv_pow, div_eq_mul_inv, mul_comm]

theorem soft_radius_transverse_entry {R : ℝ} (hR : 0 < R)
    (p : TorusMode) (i j : Fin 4) :
    wilsonTransverseEntry (osAxis i) (osAxis j) (softRadiusMomentum R p) =
      wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p) := by
  unfold wilsonTransverseEntry softRadiusMomentum
  exact congrArg (fun S : Submodule ℝ OSFourSpace =>
    ⟪(osAxis i).val, Sᗮ.starProjection (osAxis j).val⟫_ℝ)
    (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hR.ne')) _)

theorem soft_radius_visit_factor {R : ℝ} (hR : 1 ≤ R) (L : VisitDepth)
    {p : TorusMode} (hp : p ≠ 0) :
    wilsonVisitFactor (softRadiusDepth hR L) (modeEnergy p) =
      wilsonVisitFactor L (softRadiusEnergy R p) := by
  have hpR : 0 < softRadiusEnergy R p :=
    div_pos (mode_energy_pos hp) (sq_pos_of_pos (zero_lt_one.trans_le hR))
  rw [wilsonVisitFactor, if_neg (softRadiusDepth hR L).2.ne',
    wilson_visit_closed_form (softRadiusDepth hR L).2 (mode_energy_pos hp),
    wilsonVisitFactor, if_neg L.2.ne', wilson_visit_closed_form L.2 hpR]
  have eq : ((softRadiusDepth hR L : VisitDepth) : ℝ) * modeEnergy p =
      (L : ℝ) * softRadiusEnergy R p := by
    dsimp [softRadiusDepth, softRadiusEnergy]
    ring
  rw [eq]

theorem soft_radius_boundary_transfer {R : ℝ} (hR : 1 ≤ R) (L : VisitDepth)
    {p : TorusMode} (hp : p ≠ 0) :
    wilsonBoundaryTransfer (softRadiusDepth hR L) (modeEnergy p) =
      wilsonBoundaryTransfer L (softRadiusEnergy R p) := by
  have hpR : 0 < softRadiusEnergy R p :=
    div_pos (mode_energy_pos hp) (sq_pos_of_pos (zero_lt_one.trans_le hR))
  rw [wilson_boundary_transfer_formula (softRadiusDepth hR L).2 (mode_energy_pos hp),
    wilson_boundary_transfer_formula L.2 hpR]
  have eq : ((softRadiusDepth hR L : VisitDepth) : ℝ) * modeEnergy p =
      (L : ℝ) * softRadiusEnergy R p := by
    dsimp [softRadiusDepth, softRadiusEnergy]
    ring
  rw [eq]

def softRadiusVisitedMatrix {R : ℝ} (hR : 1 ≤ R) (L : VisitDepth) (p : TorusMode) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((R ^ 2 : ℝ) : ℂ) • wilsonVisitedMatrix (softRadiusDepth hR L) p

theorem soft_radius_root_gram {R : ℝ} (hR : 1 ≤ R)
    (L : VisitDepth) (p : TorusMode) (i j : Fin 4) :
    inner ℂ (softRadiusRootColumn hR L p i) (softRadiusRootColumn hR L p j) =
      softRadiusVisitedMatrix hR L p i j := by
  rw [softRadiusRootColumn, softRadiusRootColumn, inner_smul_left, inner_smul_right,
    visit_root_column_gram (softRadiusDepth hR L).2.le]
  simp only [softRadiusVisitedMatrix, Matrix.smul_apply, smul_eq_mul, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

/-- The constructed covariance has precisely the physical momentum,
projector and common-depth transfer stated in the source. -/
theorem soft_radius_visited_matrix_apply {R : ℝ} (hR : 1 ≤ R)
    (L : VisitDepth) {p : TorusMode} (hp : p ≠ 0) (i j : Fin 4) :
    softRadiusVisitedMatrix hR L p i j =
      ((wilsonTransverseEntry (osAxis i) (osAxis j) (softRadiusMomentum R p) *
        wilsonVisitFactor L (softRadiusEnergy R p) /
          (2 * softRadiusEnergy R p) : ℝ) : ℂ) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  rw [softRadiusVisitedMatrix, Matrix.smul_apply, smul_eq_mul, wilsonVisitedMatrix,
    ← modeEnergy, soft_radius_visit_factor hR L hp, soft_radius_transverse_entry hRpos]
  have he : R ^ 2 * (wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p) *
      wilsonVisitFactor L (softRadiusEnergy R p) / (2 * modeEnergy p)) =
      wilsonTransverseEntry (osAxis i) (osAxis j) (wilsonIntegerMomentum p) *
        wilsonVisitFactor L (softRadiusEnergy R p) / (2 * softRadiusEnergy R p) := by
    dsimp only [softRadiusEnergy]
    field_simp
  simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal he

/-- The feature covariance is the full physical Fourier sum, with
both interval factors and with the photon zero mode fixed. -/
theorem soft_radius_interval_covariance {R : ℝ} (hR : 1 ≤ R)
    (L : VisitDepth) (i j : Fin 4) (a b : HopLength) (x y : Torus) :
    HasSum (fun p : TorusMode => if p = 0 then 0 else
      (conj (softRadiusSegment R p i a x) * softRadiusVisitedMatrix hR L p i j *
        softRadiusSegment R p j b y).re)
      (inner ℝ (softRadiusPhotonFeature hR (i, L, a, x))
        (softRadiusPhotonFeature hR (j, L, b, y))) := by
  convert lp.hasSum_inner (𝕜 := ℝ) (softRadiusPhotonFeature hR (i, L, a, x))
    (softRadiusPhotonFeature hR (j, L, b, y)) using 1
  funext p
  symm
  rw [soft_radius_photon_feature_mode, soft_radius_photon_feature_mode]
  by_cases hp : p = 0
  · subst p
    simp
  simp only [if_neg hp, real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right,
    soft_radius_root_gram]
  exact congrArg Complex.re (mul_comm _ _)

/-- A finite fixed-radius variance budget follows from the four
actual allowed-interval features. It is sufficient for the common
return law's moments and makes no radius-uniform variance assertion. -/
theorem soft_radius_interval_variance {R : ℝ} (hR : 1 ≤ R) (t : IntervalSlot) :
    ‖softRadiusPhotonFeature hR t‖ ^ 2 ≤
      16 * R ^ 4 * intervalVarianceCap (softRadiusDepth hR t.2.1) := by
  let a := photonFeature (softRadiusAuxSlot hR t true 0)
  let b := photonFeature (softRadiusAuxSlot hR t false 1)
  let c := photonFeature (softRadiusAuxSlot hR t true 1)
  let d := photonFeature (softRadiusAuxSlot hR t false 2)
  let B := intervalVarianceCap (softRadiusDepth hR t.2.1)
  have ha : ‖a‖ ^ 2 ≤ B := interval_variance_bound _
  have hb : ‖b‖ ^ 2 ≤ B := interval_variance_bound _
  have hc : ‖c‖ ^ 2 ≤ B := interval_variance_bound _
  have hd : ‖d‖ ^ 2 ≤ B := interval_variance_bound _
  have hn : ‖(a - b) + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_sub_le _ _).trans (add_le_add_right
      ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)) _)
  have hs : ‖(a - b) + c - d‖ ^ 2 ≤ 16 * B := by
    have hn₂ := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖),
      sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖),
      sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]
  change ‖(R ^ 2 : ℝ) • ((a - b) + c - d)‖ ^ 2 ≤ _
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg R), mul_pow,
    show (R ^ 2) ^ 2 = R ^ 4 by ring]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by dsimp [B]; ring)

theorem soft_radius_interval_variance_original_depth {R : ℝ} (hR : 1 ≤ R) (t : IntervalSlot) :
    ‖softRadiusPhotonFeature hR t‖ ^ 2 ≤ 16 * R ^ 5 * intervalVarianceCap t.2.1 := by
  apply (soft_radius_interval_variance hR t).trans_eq
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  unfold intervalVarianceCap softRadiusDepth
  rw [Real.sqrt_div t.2.1.2.le, Real.sqrt_sq hRpos.le]
  field_simp [hRpos.ne', (Real.sqrt_pos.mpr t.2.1.2).ne']

def IsRadiusIntervalField {R : ℝ} (hR : 1 ≤ R)
    (ν : Measure PhotonSample) (Z : IntervalSlot → PhotonSample → ℝ) : Prop :=
  IsProjectiveLimit (α := fun _ => ℝ) ν (formCovariance PhotonHilbert).family ∧
    ∀ t, Z t =ᵐ[ν] (fun z => z (softRadiusPhotonFeature hR t))

/-- One ordinary Gaussian law supplies all physical intervals at the
same radius, including their correlations with every Hilbert probe. -/
theorem soft_radius_interval_field {R : ℝ} (hR : 1 ≤ R) :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot → PhotonSample → ℝ),
      IsProbabilityMeasure ν ∧ IsRadiusIntervalField hR ν Z ∧
      Measurable (fun p : IntervalSlot × PhotonSample => Z p.1 p.2) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → IntervalSlot),
        ν.map (fun z i => Z (t i) z) =
          (formCovariance PhotonHilbert).law (softRadiusPhotonFeature hR ∘ t) := by
  obtain ⟨ν, Z, hprob, hproj, hm, eq⟩ :=
    joint_gaussian_readout (softRadiusPhotonFeature hR) (soft_radius_photon_feature_strong hR)
  refine ⟨ν, Z, hprob, ⟨hproj, eq⟩, hm, ?_⟩
  intro ι _ _ t
  have same : (fun z i => Z (t i) z) =ᵐ[ν]
      (fun z => z ∘ (softRadiusPhotonFeature hR ∘ t)) := by
    filter_upwards [ae_all_iff.mpr (fun i => eq (t i))] with z hz
    exact funext hz
  rw [Measure.map_congr same, osPositiveGaussian_projection _ _ hproj]

end UV.WilsonSoft
