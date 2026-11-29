import UV.ContinueWilsonVisitTorus
import UV.ContinueWilsonVisitDepthLaw
import UV.ContinueWilsonMarkedReturnLaw

/-! Sharp shared-depth condition for the actual four-axis Wilson photon
budget on the fixed 2π-periodic carrier, and its marked normal preparation. -/

noncomputable section
open MeasureTheory Set Real Finset
open scoped ENNReal
namespace UV

theorem wilson_budget_at_zero : wilsonVisitBudget 0 = ∞ := by
  apply top_unique
  rw [←wilson_slice_at_zero]
  exact (wilson_visit_budget_comparison le_rfl).1

theorem wilson_budget_sharp_bounds {L : ℝ} (hL : 0<L) :
    wilsonVisitBudget L ≤ ENNReal.ofReal (312*(1+|wilsonAxisSum|)/√L) ∧
      (L ≤ 1 → ENNReal.ofReal (exp (-2)/(48*√L)) ≤ wilsonVisitBudget L) := by
  obtain ⟨hl,hu⟩ := wilson_visit_budget_comparison hL.le
  constructor
  · apply hu.trans
    calc
      _ ≤ (ENNReal.ofReal 4 * ENNReal.ofReal (1+|wilsonAxisSum|)) * ENNReal.ofReal (78/√L) := by
        apply mul_le_mul' _ (wilson_slice_upper hL)
        have he : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
        rw [he]
        apply mul_le_mul_left'
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by linarith))
      _ = _ := by
        rw [←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  · exact fun h => (wilson_slice_lower hL h).trans hl

theorem wilson_budget_depth_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (hn : 0<n) :
    (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂μ) < ∞ ↔ μ {0}=0 ∧
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ) < ∞ := by
  apply wilson_depth_law_test μ hn wilsonVisitBudget (c := exp (-2)/48) (C := 312*(1+|wilsonAxisSum|))
    (by positivity) (by positivity) wilson_budget_at_zero
  · intro L hL hl
    simpa only [div_div] using (wilson_budget_sharp_bounds hL).2 hl
  · exact fun _ h => (wilson_budget_sharp_bounds h).1

/-- The unnormalized measure induced by the actual marked and returned diffusion. -/
def wilsonNormalReturnMeasure (d : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun L : ℝ => ENNReal.ofReal ((2*π*L)⁻¹ * exp (-L-d^2/L))

theorem wilson_return_measure_gaussians (d : ℝ) :
    wilsonNormalReturnMeasure d =
      (volume.restrict (Ioi 0)).withDensity (fun L => ENNReal.ofReal (wilsonNormalReturnDensity d L)) := by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  rw [wilson_marked_return_density d hL]

/-- Computes the nonnegative integral, including every inverse moment,
before normalizing the preparation. -/
theorem wilson_return_measure_moment {d : ℝ} (hd : 0<d) (u : ℝ) :
    (∫⁻ L, ENNReal.ofReal (L^u) ∂wilsonNormalReturnMeasure d) =
      ENNReal.ofReal (d^u / π * modifiedBesselK u (2*d)) := by
  rw [wilsonNormalReturnMeasure,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ←wilson_marked_return_moment hd u,ofReal_integral_eq_lintegral_ofReal (wilson_marked_return_integrable hd u)]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro L hL
    change 0<L at hL
    dsimp only [Pi.mul_apply]
    rw [wilson_marked_return_density d hL,←ENNReal.ofReal_mul (by positivity : 0 ≤ (2*π*L)⁻¹ * exp (-L-d^2/L)),mul_comm]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
    change 0<L at hL
    rw [wilson_marked_return_density d hL]
    exact mul_nonneg (Real.rpow_nonneg hL.le _) (by positivity)

theorem wilson_prepared_budget_finite {d : ℝ} (hd : 0<d) (n : ℕ) :
    (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂wilsonNormalReturnMeasure d) < ∞ := by
  let μ := wilsonNormalReturnMeasure d
  have hm : μ univ < ∞ := by
    have h := wilson_return_measure_moment hd 0
    simpa only [Real.rpow_zero,ENNReal.ofReal_one,lintegral_one] using h.trans_lt ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure μ := ⟨hm⟩
  cases n with
  | zero => simp only [pow_zero,setLIntegral_one]; exact measure_lt_top _ _
  | succ n =>
    apply (wilson_budget_depth_iff μ (Nat.succ_pos _)).mpr
    constructor
    · exact ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (0:ℝ))
    · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt
        ((wilson_return_measure_moment hd (-((n+1:ℕ):ℝ)/2)).trans_lt ENNReal.ofReal_lt_top)

end UV
