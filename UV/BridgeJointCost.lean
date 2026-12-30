import UV.NormalBridgePhase

/-! The relative variance may be arbitrarily small under the joint
law. Both costs take the value infinity at the zero atom. -/
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace UV.Joint

def F (b : ℝ) := (1+b)*exp b*exponentialIntegral b-1
def L (b : ℝ) := max 0 (log (1/b))
def charge (b : ℝ) : ℝ≥0∞ := if b = 0 then ⊤ else ENNReal.ofReal (F b)
def logCost (b : ℝ) : ℝ≥0∞ := if b = 0 then ⊤ else ENNReal.ofReal (L b)
def A := 2*exp 1
def C := 2+|eulerMascheroniConstant|

theorem F_nonneg {b : ℝ} (hb : 0 < b) : 0 ≤ F b := by
  have h := jointBridgeBubble_exact hb zero_lt_one
  simp only [one_pow,one_mul] at h
  have e : 0 ≤ F b / (16 * π^2) := by
    unfold F
    rw [←h]
    apply mul_nonneg (by positivity)
    exact integral_nonneg fun q => by positivity
  simpa only [zero_mul] using (le_div_iff₀ (by positivity : 0 < 16*π^2)).mp e

theorem E_tail {b : ℝ} (hb : 0 < b) : exponentialIntegral b ≤ exp (-b)/b := by
  rw [←integral_exp_neg_Ioi,←integral_div]
  refine integral_mono_ae (exponentialIntegral_integrable hb) ((integrableOn_exp_neg_Ioi b).div_const b) ?_
  filter_upwards [ae_restrict_mem (s:=Ioi b) measurableSet_Ioi] with x hx
  exact div_le_div_of_nonneg_left (exp_pos _).le hb (le_of_lt hx)

theorem joint_cost_bounds {b : ℝ} (hb : 0 < b) :
    F b ≤ A*(L b+C) ∧ L b ≤ F b+C := by
  have hC : 2 ≤ C := le_add_of_nonneg_right (abs_nonneg _)
  have hA : 1 ≤ A := by unfold A;linarith [one_le_exp_iff.mpr (zero_le_one : (0:ℝ) ≤ 1)]
  have hL : 0 ≤ L b := le_max_left _ _
  have hF := F_nonneg hb
  rcases le_total b 1 with small|big
  · have e : L b = -log b := by
      rw [L,one_div,log_inv,max_eq_right (neg_nonneg.mpr (log_nonpos hb.le small))]
    have hE : 0 ≤ exponentialIntegral b := by
      unfold exponentialIntegral
      apply setIntegral_nonneg measurableSet_Ioi
      intro t ht
      exact div_nonneg (exp_pos _).le (hb.trans ht).le
    have h := abs_le.mp (exponentialIntegral_error_bound hb)
    have hl : 1 ≤ (1+b)*exp b := one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_exp_iff.mpr hb.le)
    have hu : (1+b)*exp b ≤ A := mul_le_mul (by linarith : 1+b ≤ 2)
      (exp_le_exp.mpr small) (exp_pos _).le (by norm_num)
    have he : exponentialIntegral b ≤ L b+C := by
      rw [e,C]
      linarith [neg_le_abs eulerMascheroniConstant]
    constructor
    · exact (sub_le_self _ zero_le_one).trans (mul_le_mul hu he hE (by linarith))
    rw [F,C,e]
    linarith [le_mul_of_one_le_left hE hl,le_abs_self eulerMascheroniConstant]
  have hu := mul_le_mul_of_nonneg_left (E_tail hb)
    (by positivity : 0 ≤ (1+b)*exp b)
  rw [exp_neg,show (1+b)*exp b*((exp b)⁻¹/b) = (1+b)/b by field_simp] at hu
  have h : F b ≤ 1 := by
    unfold F
    linarith [(div_le_iff₀ hb).mpr (by linarith : 1+b ≤ 2*b)]
  have l : L b = 0 := by rw [L,one_div,log_inv,max_eq_left (neg_nonpos.mpr (log_nonneg big))]
  exact ⟨h.trans (one_le_mul_of_one_le_of_one_le hA (by linarith)),by linarith⟩

theorem extended_comparison {b : ℝ} (hb : 0 ≤ b) :
    charge b ≤ ENNReal.ofReal A*(logCost b + ENNReal.ofReal C) ∧
    logCost b ≤ charge b + ENNReal.ofReal C := by
  have hA : 0 < A := by unfold A; positivity
  rcases hb.eq_or_lt with h|h
  · subst b
    simp [charge,logCost,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hA).ne']
  rw [charge,logCost,if_neg h.ne',if_neg h.ne']
  have e := joint_cost_bounds h
  refine ⟨(ENNReal.ofReal_le_ofReal e.1).trans ?_,
    (ENNReal.ofReal_le_ofReal e.2).trans ENNReal.ofReal_add_le⟩
  rw [ENNReal.ofReal_mul hA.le]
  exact mul_le_mul_of_nonneg_left ENNReal.ofReal_add_le bot_le

theorem joint_law_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (b : Ω → ℝ) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) :
    (∫⁻ x, charge (b x) ∂μ) < ⊤ ↔ (∫⁻ x, logCost (b x) ∂μ) < ⊤ := by
  constructor
  · intro h
    refine (lintegral_mono_ae (hb.mono (fun x hx => (extended_comparison hx).2))).trans_lt ?_
    rw [lintegral_add_right _ measurable_const,lintegral_const]
    exact ENNReal.add_lt_top.mpr ⟨h,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩
  intro h
  refine (lintegral_mono_ae (hb.mono (fun x hx => (extended_comparison hx).1))).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨h,ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)⟩)

end UV.Joint
