import UV.ContinueFiveBallSharp

/-! The two envelopes in displays 835 and 853 on a fixed Euclidean
sector plane. Both use the four-coordinate displacement readout. -/
noncomputable section
namespace UV.EditionHard
open UV.SectorPlane MeasureTheory Real

local notation "E" => OSFourSpace
variable (T : E →ₗᵢ[ℝ] WilsonBallSpace (Fin 248)) (L : ℝ)

def readout := normalPhotonForm L T.toContinuousLinearMap

theorem readout_cont : Continuous (readout T L) :=
  normal_photon_form_continuous _ _

theorem readout_bound (hL : 0<L) :
    ∃ B : ℝ, 0<B ∧ ∀ p, ‖readout T L p‖ * (1+‖p‖)^20 ≤ B := by
  obtain ⟨B,hB,h⟩ := normal_shell_characteristic_sharp (Fin 248) (by simp)
  let c := 1+L⁻¹
  have hc : 0<c := by unfold c; positivity
  refine ⟨B*c^20,by positivity,fun p => ?_⟩
  have hm := h (L • T p)
  rw [norm_smul,Real.norm_of_nonneg hL.le,T.norm_map] at hm
  have h1 : 1+‖p‖ ≤ c*(1+L*‖p‖) := by
    unfold c
    field_simp
    nlinarith [mul_nonneg (sq_nonneg L) (norm_nonneg p)]
  apply (mul_le_mul hm (pow_le_pow_left₀ (by positivity) h1 20) (by positivity) (by positivity)).trans
  rw [mul_pow,←mul_assoc,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hB.le
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp; positivity) (by norm_num)

def sewn (p : E) :=
  ‖readout T L p‖^2 * (√(1+‖p‖^2))^12 * min 1 ‖p‖ ^ 2 / ‖p‖ ^ 2

def leg (p : E) := (√(1+‖p‖^2))^6 * min 1 ‖p‖

/-- Two incident slots with the component estimate (11.189), including
two slots on a single charged component. The factors A and B can
contain all remaining marks. -/
theorem sewing (p : E) (a b A B : ℝ)
    (ha : |a| ≤ A*leg p) (hb : |b| ≤ B*leg (-p)) :
    |a*b| * ‖readout T L p‖^2 / ‖p‖^2 ≤ A*B*sewn T L p := by
  rw [abs_mul]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul ha hb (abs_nonneg b)
      ((abs_nonneg a).trans ha)) (sq_nonneg _)) (sq_nonneg _)).trans_eq
  unfold leg sewn
  rw [norm_neg]
  ring

theorem sewing_loop (p : E) (a A : ℝ) (ha : |a| ≤ A*leg p*leg (-p)) :
    |a| * ‖readout T L p‖^2 / ‖p‖^2 ≤ A*sewn T L p := by
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha
    (sq_nonneg _)) (sq_nonneg _)).trans_eq
  unfold leg sewn
  rw [norm_neg]
  ring

theorem sewing_bound (hL : 0<L) :
    ∃ C : ℝ, 0<C ∧ ∀ p, sewn T L p ≤ C * normalPhotonWeight 8 p := by
  obtain ⟨B,hB,h⟩ := readout_bound T L hL
  refine ⟨B,hB,fun p => ?_⟩
  have hs : √(1+‖p‖^2) ≤ 1+‖p‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg p]⟩
  have hr : ‖readout T L p‖ ≤ 1 := normal_shell_characteristic_le_one _
  have hh : ‖readout T L p‖^2 ≤ ‖readout T L p‖ := by nlinarith [norm_nonneg (readout T L p)]
  apply le_trans (b:=‖readout T L p‖ * (1+‖p‖)^12)
  · unfold sewn
    by_cases hp : p=0
    · simp [hp]
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul (mul_le_mul hh (pow_le_pow_left₀ (sqrt_nonneg _) hs _) (by positivity)
      (norm_nonneg _)) (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2)
        (sq_nonneg _) (by positivity)
  rw [normalPhotonWeight,←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_assoc,←pow_add]
  exact h p

theorem integrable_bounded {f : E → ℝ} (hm : Measurable f) (hn : ∀ p, 0≤f p)
    (hb : ∃ C : ℝ, 0<C ∧ ∀ p, f p ≤ C * normalPhotonWeight 8 p) :
    Integrable f ∧ ∃ C : ℝ, ∀ p, |f p| ≤ C := by
  obtain ⟨C,hC,h⟩ := hb
  constructor
  · have hi : Integrable (fun p : E => normalPhotonWeight 8 p) :=
      normal_photon_weight_integrable volume (by simp)
    exact (hi.const_mul C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      (Real.norm_of_nonneg (hn p)).le.trans (h p))
  · refine ⟨C,fun p => ?_⟩
    rw [abs_of_nonneg (hn p)]
    apply (h p).trans
    rw [normalPhotonWeight,←div_eq_mul_inv]
    exact div_le_self hC.le (one_le_pow₀ (by simp))

theorem sewing_integrable (hL : 0<L) :
    Integrable (sewn T L) ∧ ∃ C : ℝ, ∀ p, |sewn T L p| ≤ C := by
  have hc := readout_cont T L
  exact integrable_bounded (by unfold sewn; fun_prop) (by intro p; unfold sewn; positivity)
    (sewing_bound T L hL)

end UV.EditionHard
