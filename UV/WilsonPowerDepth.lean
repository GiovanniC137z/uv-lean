import UV.ContinueWilsonVisitBudgetLaw
import UV.ContinueNetworkSchwinger

/-! Power-law preparations for the shared-depth Wilson graph test. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace UV

/-- The common depth law has density β L^(β−1) on (0,1]. -/
def wilsonPowerDepth (β : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 1)).withDensity (fun L : ℝ => ENNReal.ofReal (β * L^(β-1)))

theorem wilson_power_depth_moment {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    (∫⁻ L, ENNReal.ofReal (L ^ (-p)) ∂wilsonPowerDepth β) =
      if p < β then ENNReal.ofReal (β/(β-p)) else ⊤ := by
  rw [wilsonPowerDepth,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← restrict_Ioo_eq_restrict_Ioc]
  have h : (∫⁻ L in Ioo (0:ℝ) 1, ENNReal.ofReal (β*L^(β-1)) * ENNReal.ofReal (L^(-p))) =
      ENNReal.ofReal β * directionalEndpointMass (β-p) 1 := by
    rw [directionalEndpointMass, ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro L hL
    dsimp only
    rw [ENNReal.ofReal_mul hβ.le,mul_assoc,←ENNReal.ofReal_mul (rpow_nonneg hL.1.le _),
      ←rpow_add hL.1,show β-1 + -p = β-p-1 by ring]
  simp only [Pi.mul_apply]
  rw [h,directionalEndpointMass_eq zero_lt_one]
  by_cases hp : p < β
  · rw [if_pos hp,if_pos (sub_pos.mpr hp),one_rpow,←ENNReal.ofReal_mul hβ.le]
    congr 1
    ring
  · rw [if_neg hp,if_neg (fun h => hp (sub_pos.mp h)),ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hβ)]

theorem wilson_power_depth_probability {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (wilsonPowerDepth β) := by
  constructor
  simpa [hβ, hβ.ne'] using wilson_power_depth_moment hβ 0

/-- The literal routed budget, with one common draw for all sewn photons,
is finite precisely below twice the density exponent. -/
theorem wilson_power_depth_budget {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 0 < n) :
    (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂wilsonPowerDepth β) < ⊤ ↔ (n:ℝ)/2 < β := by
  letI := wilson_power_depth_probability hβ
  have zero : (wilsonPowerDepth β) {0} = 0 :=
    ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous)
      (measure_singleton (0:ℝ))
  have restrict : (wilsonPowerDepth β).restrict (Ioc 0 1) = wilsonPowerDepth β := by
    rw [wilsonPowerDepth,restrict_withDensity measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_self]
  rw [wilson_budget_depth_iff _ hn,restrict,neg_div, wilson_power_depth_moment hβ, and_iff_right zero]
  split_ifs <;> simp_all

/-- A uniform draw on (0,1] passes at one sewn photon and already fails
at two, where the positive budget integral is infinite. -/
theorem wilson_uniform_depth_one_two :
    (∫⁻ L in Ici (0:ℝ), wilsonVisitBudget L ∂wilsonPowerDepth 1) < ⊤ ∧
    (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^2 ∂wilsonPowerDepth 1) = ⊤ := by
  constructor
  · simpa using (wilson_power_depth_budget (β := 1) zero_lt_one (n := 1) (by decide)).mpr (by norm_num)
  · apply top_unique
    apply le_of_not_gt
    rw [wilson_power_depth_budget zero_lt_one (by decide : 0 < 2)]
    norm_num

end UV
