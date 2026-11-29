import UV.ChargedBridgeNormalization

/-! One normalized depth probability for every photon order of a
fixed charged Dirichlet mode. -/

noncomputable section
open Set MeasureTheory Real UV.CollarEigenmode
open scoped ENNReal
namespace UV.ChargedBridge

def normalizedDuration (μ : Measure ℝ) : Measure ℝ :=
  ((durationMeasure μ) univ)⁻¹ • durationMeasure μ

/-- A single finite, nonzero return normalization suffices for every
fixed order once all short-duration inverse moments are finite. -/
theorem midpoint_normalized_wilson (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hshort : ∀ p : ℝ, 0 < p → (∫⁻ r, shortReturn p r ∂μ) < ⊤) :
    let ρ := normalizedDuration μ
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
      (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (L^(-p)) ∂ρ) < ⊤) ∧
      ∀ n : ℕ, (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂ρ) < ⊤ := by
  let ν := durationMeasure μ
  letI : IsFiniteMeasure ν := duration_finite μ zero_le_one (hshort 1 zero_lt_one)
  have hZ : ν univ ≠ 0 := (duration_positive μ).ne'
  have hprob : IsProbabilityMeasure (normalizedDuration μ) := by
    constructor
    change (ν univ)⁻¹ * ν univ = 1
    exact ENNReal.inv_mul_cancel hZ (measure_ne_top _ _)
  letI := hprob
  have hzero : (normalizedDuration μ) {0} = 0 := by
    have hzν : ν {0} = 0 :=
      ((withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (0:ℝ))
    change (ν univ)⁻¹ * ν {0} = 0
    rw [hzν,mul_zero]
  have small (p : ℝ) (hp : 0 < p) :
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-p)) ∂normalizedDuration μ) < ⊤ := by
    rw [normalizedDuration,Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,duration_short_moment]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hZ)) (hshort p hp)
  refine ⟨hprob,hzero,?_,?_⟩
  · intro p hp
    rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
    apply (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨small p hp,?_⟩)
    calc
      _ ≤ ∫⁻ _ in Ioi (1:ℝ), (1:ℝ≥0∞) ∂normalizedDuration μ := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro L hL
        rw [←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (rpow_le_one_of_one_le_of_nonpos (le_of_lt hL) (neg_nonpos.mpr hp.le))
      _ < ⊤ := by simp
  · intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [wilson_budget_depth_iff _ (Nat.succ_pos n),and_iff_right hzero,neg_div]
      exact small _ (by positivity)

/-- Both the normalization and every positive inverse moment are evaluated
using the same midpoint and the same return. The Wilson budget uses the
resulting single probability at each finite order. -/
theorem charged_mode_normalized_wilson {j E : ℝ} (hj : j ≠ 0) (hE : 0 ≤ E)
    {u g : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hz : u 0 = 0)
    (hdu : ∀ x ∈ Ioo 0 1, HasDerivAt u (g x) x)
    (hdg : ∀ x ∈ Ioo 0 1, HasDerivAt g ((potential j x-E)*u x) x)
    (hn : (∫ r in Ioc (0:ℝ) 1, u r^2)=1) :
    let ρ := normalizedDuration (midpointLaw u)
    IsProbabilityMeasure ρ ∧ ρ {0} = 0 ∧
      (∀ p : ℝ, 0 < p → (∫⁻ L in Ioi (0:ℝ), ENNReal.ofReal (L^(-p)) ∂ρ) < ⊤) ∧
      ∀ n : ℕ, (∫⁻ L in Ici (0:ℝ), (wilsonVisitBudget L)^n ∂ρ) < ⊤ := by
  letI := midpoint_probability hu hn
  exact midpoint_normalized_wilson _ (fun _ hp => charged_mode_short_return hj hE hp hu hz hdu hdg hn)

end UV.ChargedBridge
