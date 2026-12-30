import UV.AngularUpperIntegral

/-! Exact annular volume and the borderline logarithm. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

def shell (P a b : ℝ) := ∫⁻ r in Ioc a b, ENNReal.ofReal (r^(4-P))

def face (P a : ℝ) :=
  if P < 5 then (1:ℝ) else if P = 5 then 1+|log (a^8)| else a^(5-P)

def edgeCost (P : ℝ) := if P=5 then 1 else |5-P|⁻¹

theorem face_one {a : ℝ} (ha : a∈R) (P : ℝ) : 1≤face P a := by
  unfold face
  split
  · exact le_rfl
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact one_le_rpow_of_pos_of_le_one_of_nonpos ha.1 ha.2 (by linarith)

theorem edge_pos (P : ℝ) : 0<edgeCost P := by
  unfold edgeCost
  split
  · exact zero_lt_one
  rename_i he
  exact inv_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he)))

theorem power_face {a : ℝ} (ha : a∈R) (P : ℝ) : a^(5-P)≤face P a := by
  unfold face
  split
  · exact rpow_le_one ha.1.le ha.2 (by linarith)
  split
  · rw [show 5-P=0 by linarith,rpow_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_rfl

theorem shell_eq {a b : ℝ} (ha : 0<a) (hab : a≤b) (P : ℝ) :
    shell P a b = ENNReal.ofReal (if P=5 then log (b/a)
      else (b^(5-P)-a^(5-P))/(5-P)) := by
  have hi : IntegrableOn (fun r => r^(4-P)) (Ioc a b) := by
    have hc : ContinuousOn (fun r => r^(4-P)) (Icc a b) :=
      continuousOn_id.rpow_const (fun r hr => Or.inl (ha.trans_le hr.1).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hf : ∀ᵐ r ∂volume.restrict (Ioc a b), 0 ≤ r^(4-P) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact rpow_nonneg (ha.trans hr.1).le _
  have hz : 0∉uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  rw [shell,←ofReal_integral_eq_lintegral_ofReal hi hf,←intervalIntegral.integral_of_le hab]
  split
  next he =>
    rw [he,show (4:ℝ)-5=-1 by norm_num]
    simp only [Real.rpow_neg_one,integral_inv hz]
  next he =>
    rw [integral_rpow (r:=4-P) (Or.inr ⟨fun h => he (by linarith),hz⟩),show 4-P+1=5-P by ring]

theorem shell_top {a : ℝ} (ha : a∈R) (P : ℝ) :
    shell P a 1 ≤ ENNReal.ofReal (edgeCost P*face P a) := by
  rw [shell_eq ha.1 ha.2,edgeCost,face]
  apply ENNReal.ofReal_le_ofReal
  have h := log_nonpos ha.1.le ha.2
  rcases lt_trichotomy P 5 with he|he|he
  · simp only [if_neg he.ne,if_pos he,one_rpow,abs_of_pos (sub_pos.mpr he),mul_one]
    rw [←one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (rpow_nonneg ha.1.le _)) (by linarith)
  · subst P
    simp only [if_neg (lt_irrefl _),log_div one_ne_zero ha.1.ne',log_one,log_pow]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    linarith
  simp only [if_neg he.ne',if_neg he.not_gt,one_rpow,abs_of_neg (sub_neg.mpr he)]
  rw [inv_mul_eq_div,div_neg,←neg_div]
  exact div_le_div_of_nonpos_of_le (show 5-P≤0 by linarith) (by linarith)

end UV.AngularWord
