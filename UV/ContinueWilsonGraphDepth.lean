import UV.ContinueWilsonCharacterRouting
import UV.ContinueWilsonVisitBoundaryTransfer

/-! Necessity from one connected source response and sufficiency for every
routed Wilson character term at the same electromagnetic order. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal ContDiff
namespace UV.WilsonCharacterRouting

theorem smooth_length_density {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2) :
    Integrable u ∧ (∀ h,h∉Icc (1:ℝ) 2 → u h=0) ∧ Function.support (fun h => (u h:ℂ)) ⊆ Icc (1:ℝ) 2 := by
  have hc : HasCompactSupport u := isCompact_Icc.of_isClosed_subset (isClosed_tsupport u) (closure_minimal hs isClosed_Icc)
  refine ⟨hu.continuous.integrable_of_hasCompactSupport hc,fun h hh => Function.notMem_support.mp (fun hy => hh (hs hy)),?_⟩
  intro h hh
  apply hs
  contrapose! hh
  simp [Function.notMem_support.mp hh]

variable {n t o : ℕ} {r : Fin 4 → ℕ} {extra : Fin t → ℕ} {N : Fin 4 → ℕ}
variable (R : WilsonCharacterRouting n t o r extra N)

theorem depth_finite_of_moment (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2)
    (b : Fin 4 → ℕ) (hn : 0<n) (h₀ : μ {0}=0)
    (hm : (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ)<⊤) :
    (∫⁻ L in Ici (0:ℝ), R.absoluteSum u b (wilsonVisitedMatrix L) ∂μ)<⊤ := by
  obtain ⟨C,hC,h⟩ := R.joint_budget hu hs b
  have hc : C*(8:ℝ≥0∞)^n<⊤ := ENNReal.mul_lt_top hC (by finiteness)
  apply lt_of_le_of_lt (b := C*8^n*∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂μ)
  · rw [←lintegral_const_mul' _ _ hc.ne]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with L hL
    simpa only [wilson_visited_matrix_budget,mul_pow,mul_assoc] using
      h (wilsonVisitedMatrix L) (fun p _ => wilson_visited_matrix_positive hL p)
  · exact ENNReal.mul_lt_top hc ((wilson_budget_depth_iff μ hn).mpr ⟨h₀,hm⟩)

/-- A single visit tests every routed graph's common depth law. Both sides
use the same real charged density, normal history and unit axial direction. -/
theorem finite_of_source_contact (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2)
    (hu₀ : ∀ h,0≤u h) (hm : 0<∫ h,u h) (b : Fin 4 → ℕ)
    (hn : 0<n) {σ : ℝ} (hσ : |σ|=1) (j : Fin 4) {p : Fin 4 → ℤ} (hp : p j=0)
    (hR : (∫⁻ L in Ici (0:ℝ), wilsonOneVisitResponse (wilsonChargedLengthMeasure u) n L σ j p ∂μ)<⊤) :
    (∫⁻ L in Ici (0:ℝ), R.absoluteSum (fun h => (u h:ℂ)) b (wilsonVisitedMatrix L) ∂μ)<⊤ := by
  obtain ⟨hi,hzero,hsc⟩ := smooth_length_density hu hs
  obtain ⟨h₀,hM⟩ := (wilson_source_one_visit_iff μ hi hu₀ hzero hm hn hσ j hp).mp hR
  exact R.depth_finite_of_moment μ (Complex.ofRealCLM.contDiff.comp hu) hsc b hn h₀ hM

end UV.WilsonCharacterRouting
