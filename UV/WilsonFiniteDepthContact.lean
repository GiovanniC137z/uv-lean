import UV.WilsonFiniteSourceContacts
import UV.ContinueWilsonVisitBoundaryTransfer

/-! The depth threshold uses the same proper-time trace, with n Gaussian
pairs on one charged visit and two opposite external probes. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Real Finset Set MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ENNReal

def repeatedTrace {n : ℕ} (p : Fin n → TorusMode) (ext : TorusMode) (j : Fin 4) (h : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t * exp (-t) : ℝ) *
    wilsonShiftedHeatTrace t (pairedSegments (Fin.cons ext p) j h) j h

theorem repeated_trace {n : ℕ} (p : Fin n → TorusMode) (ext : TorusMode) (j : Fin 4) (h : ℝ) :
    (repeatedTrace p ext j h).re = wilsonDisplacedKernel h *
      (‖wilsonSegmentMark (ext j) h‖^2 * ∏ i, ‖wilsonSegmentMark (p i j) h‖^2) := by
  rw [repeatedTrace, heat_trace_pair_contact, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]

def repeatedContact (u : ℝ → ℝ) (n : ℕ) (L : ℝ) (j : Fin 4) (ext : TorusMode) : ℝ≥0∞ :=
  ∑' p : Fin n → TorusMode, ∫⁻ h in Icc (1 : ℝ) 2, ENNReal.ofReal (u h * (repeatedTrace p ext j h).re) *
    ∏ i, wilsonVisitDiagonal L j (p i)

theorem repeated_contact_identification {u : ℝ → ℝ} (hu : Integrable u) (nonneg : ∀ h,0 ≤ u h)
    (supp : ∀ h,h ∉ Icc (1 : ℝ) 2 → u h = 0) (positive : 0 < ∫ h,u h) (n : ℕ) (L : ℝ) (j : Fin 4) (ext : TorusMode) :
    repeatedContact u n L j ext = wilsonOneVisitResponse (wilsonChargedLengthMeasure u) n L 1 j ext := by
  obtain ⟨hi,hn,_,_⟩ := wilson_charged_length hu nonneg supp positive
  apply tsum_congr
  intro p
  unfold wilsonChargedLengthMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict _ measurableSet_Icc
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro h hh
  have group : u h * (repeatedTrace p ext j h).re = wilsonChargedLength u h *
      (‖wilsonSegmentMark (ext j) h‖^2 * ∏ i, ‖wilsonSegmentMark (p i j) h‖^2) := by
    rw [repeated_trace, wilsonChargedLength, mul_assoc]
  dsimp only [Pi.mul_apply]
  rw [group, ENNReal.ofReal_mul (hn h), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => sq_nonneg _)]
  simp only [wilsonContactLine, one_mul, prod_mul_distrib, mul_assoc]

/-- This single graph has exactly n internal photons. Both external
amputated readouts use the same positive-return transfer as the rest
of the source. The statement includes the zero-duration atom. -/
theorem depth_contact_exact_test (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ → ℝ}
    (hu : Integrable u) (nonneg : ∀ h,0 ≤ u h) (supp : ∀ h,h ∉ Icc (1 : ℝ) 2 → u h = 0)
    (positive : 0 < ∫ h,u h) {n : ℕ} (hn : 0 < n) (j : Fin 4) {ext : TorusMode} (perp : ext j = 0) :
    (∫⁻ L in Ici (0 : ℝ), ENNReal.ofReal ((wilsonBoundaryTransfer L (‖wilsonIntegerMomentum ext‖^2))^2) *
      repeatedContact u n L j ext ∂μ) < ⊤ ↔
      μ {0} = 0 ∧ (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal (L^(-(n : ℝ)/2)) ∂μ) < ⊤ := by
  simp_rw [repeated_contact_identification hu nonneg supp positive]
  exact wilson_source_boundary_one_visit_iff μ hu nonneg supp positive hn (by norm_num : |(1 : ℝ)|=1) j perp

end UV.WilsonCharge
