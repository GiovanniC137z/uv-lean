import UV.WilsonFiniteSourceBudget
import UV.ContinueWilsonVisitChargedTrace

/-! The necessary tests are literal contacts on one charged visit.
The proper-time trace can be performed with all opposite photon pairs in
place. At charged momentum zero the same pairs are already nonnegative. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Real Finset Set MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open UV.ContinueCurvatureModes
open scoped ContDiff ENNReal ComplexOrder ComplexConjugate

def pairedSegments {n : ℕ} (P : Fin n → TorusMode) (j : Fin 4) (h : ℝ) (x : Torus) : ℂ :=
  ∏ i, segmentCharacter (P i) j h x * segmentCharacter (-(P i)) j h x

theorem paired_segments_value {n : ℕ} (P : Fin n → TorusMode) (j : Fin 4) (h : ℝ) (x : Torus) :
    pairedSegments P j h x = ∏ i, ((‖wilsonSegmentMark (P i j) h‖^2 : ℝ) : ℂ) := by
  apply prod_congr rfl
  intro i _
  simp only [segmentCharacter, torusCharacter_neg, Pi.neg_apply]
  rw [show torusCharacter (P i) x * _ * (conj (torusCharacter (P i) x) * _) =
      (torusCharacter (P i) x * conj (torusCharacter (P i) x)) *
      (wilsonSegmentMark (P i j) h * wilsonSegmentMark (-(P i j)) h) by ring,
    wilson_segment_opposite, Complex.mul_conj, ← Complex.sq_norm, torusCharacter_point_norm]
  norm_num

theorem zero_mode_pair_contact {n : ℕ} (P : Fin n → TorusMode) (j : Fin 4) (h : ℝ) :
    sampleHop 0 0 j h (pairedSegments P j h) = ∏ i, ((‖wilsonSegmentMark (P i j) h‖^2 : ℝ) : ℂ) := by
  rw [sampleHop]
  simp_rw [paired_segments_value]
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul, sub_zero,
    integral_mul_const, ← torusCharacter_neg, neg_zero, torus_character_integral, if_true]

/-- The physical displaced trace with all photon pairs, before stripping
its scalar spin trace and fixed inverse mass. -/
theorem heat_trace_pair_contact {n : ℕ} (P : Fin n → TorusMode) (j : Fin 4) (h : ℝ) :
    (∫ t in Ioi (0 : ℝ), (t * exp (-t) : ℝ) * wilsonShiftedHeatTrace t (pairedSegments P j h) j h) =
      (wilsonDisplacedKernel h : ℂ) * ∏ i, ((‖wilsonSegmentMark (P i j) h‖^2 : ℝ) : ℂ) := by
  rw [wilson_first_displaced_trace]
  simp_rw [paired_segments_value]
  simp

def twoMarkTrace (j : Fin 4) (p : TorusMode) (h : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t * exp (-t) : ℝ) *
    wilsonShiftedHeatTrace t (pairedSegments (fun _ : Fin 1 => p) j h) j h

theorem two_mark_trace (j : Fin 4) (p : TorusMode) (h : ℝ) :
    (twoMarkTrace j p h).re = wilsonDisplacedKernel h * ‖wilsonSegmentMark (p j) h‖^2 := by
  rw [twoMarkTrace, heat_trace_pair_contact, Fin.prod_univ_one]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Necessity is witnessed by the actual order-ge² vacuum trace. Its
spin factor is nonzero for w>0 and identical on both orientations. -/
theorem two_mark_exact_test {u : ℝ → ℝ} (hu : Integrable u) (hpos : ∀ h, 0 ≤ u h)
    (hs : ∀ h, h ∉ Icc (1 : ℝ) 2 → u h = 0) (hm : 0 < ∫ h,u h)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) :
    (∑' t : Fin 4 × TorusMode, wilsonPhotonDiagonal D t.1 t.2 *
      ENNReal.ofReal (∫ h, u h * (twoMarkTrace t.1 t.2 h).re)) < ⊤ ↔ wilsonPhotonBudget D < ⊤ := by
  have eq (j : Fin 4) (p : TorusMode) : (∫ h, u h * (twoMarkTrace j p h).re) =
      wilsonLengthResponse (wilsonChargedLength u) (p j) := by
    simp only [two_mark_trace, wilsonLengthResponse, wilsonChargedLength, mul_assoc]
  simp_rw [eq]
  exact wilson_source_photon_sewing_iff D hu hpos hs hm

private theorem mark_norm_square_even (m : ℤ) (h : ℝ) :
    ‖wilsonSegmentMark m (-h)‖^2 = ‖wilsonSegmentMark m h‖^2 := by
  by_cases hz : m = 0
  · simp [hz, wilson_segment_zero]
  · apply mul_left_cancel₀ (pow_ne_zero 2 (Int.cast_ne_zero.mpr hz : (m : ℝ) ≠ 0))
    rw [wilson_segment_square hz, wilson_segment_square hz, mul_neg, Real.cos_neg]

/-- Both orientations of the actual spin-traced contact reinforce one
another. The common inverse mass and the sign of the convention for
the logarithm are independent of the Fourier indices. -/
theorem two_orientations_trace (m w : ℝ) (j : Fin 4) (p : TorusMode) (h : ℝ) :
    (∑ b : Bool, (wilsonVisitSpin j (portSign b) h w).trace.re /
        (m+4*w) * (twoMarkTrace j p (portSign b*h)).re) =
      (-4*w/(m+4*w)) * (twoMarkTrace j p h).re := by
  simp only [Fintype.sum_bool, wilson_visit_spin_trace, portSign, Bool.false_eq_true, if_false, if_true,
    one_mul, neg_one_mul, two_mark_trace, wilson_displaced_even, mark_norm_square_even]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  norm_num
  ring

theorem spin_contact_exact_test {m w : ℝ} (hm : 0 < m) (hw : 0 < w)
    {u : ℝ → ℝ} (hu : Integrable u) (hpos : ∀ h,0 ≤ u h)
    (hs : ∀ h,h ∉ Icc (1 : ℝ) 2 → u h = 0) (mass : 0 < ∫ h,u h)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) :
    (∑' t : Fin 4 × TorusMode, wilsonPhotonDiagonal D t.1 t.2 *
      ENNReal.ofReal |∫ h, u h * ∑ b : Bool, (wilsonVisitSpin t.1 (portSign b) h w).trace.re / (m+4*w) *
        (twoMarkTrace t.1 t.2 (portSign b*h)).re|) < ⊤ ↔ wilsonPhotonBudget D < ⊤ := by
  let A := -4*w/(m+4*w)
  have ha : 0 < |A| := abs_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num) hw.ne') (by positivity))
  have factor (t : Fin 4 × TorusMode) : (∫ h, u h * ∑ b : Bool,
      (wilsonVisitSpin t.1 (portSign b) h w).trace.re / (m+4*w) * (twoMarkTrace t.1 t.2 (portSign b*h)).re) =
      A * ∫ h,u h * (twoMarkTrace t.1 t.2 h).re := by
    simp_rw [two_orientations_trace]
    conv_rhs => rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun h => by dsimp only [A]; ring)
  have nn (t : Fin 4 × TorusMode) : 0 ≤ ∫ h, u h * (twoMarkTrace t.1 t.2 h).re := by
    apply integral_nonneg
    intro h
    change 0 ≤ u h * (twoMarkTrace t.1 t.2 h).re
    by_cases hh : h ∈ Icc (1 : ℝ) 2
    · rw [two_mark_trace]
      exact mul_nonneg (hpos h) (mul_nonneg (wilson_displaced_positive hh).le (sq_nonneg _))
    · simp [hs h hh]
  simp_rw [factor, abs_mul, abs_of_nonneg (nn _), ENNReal.ofReal_mul ha.le, mul_left_comm (wilsonPhotonDiagonal D _ _)]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_lt_top_iff]
  simp only [ENNReal.ofReal_lt_top, true_and, ENNReal.ofReal_eq_zero, not_le.mpr ha, false_or]
  have drop (x : ℝ≥0∞) : (x < ⊤ ∨ x = 0) ↔ x < ⊤ :=
    ⟨fun h => h.elim id (fun eq => eq ▸ ENNReal.zero_lt_top), Or.inl⟩
  rw [drop]
  exact two_mark_exact_test hu hpos hs mass D

end UV.WilsonCharge
