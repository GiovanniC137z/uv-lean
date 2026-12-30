import UV.AngularShell

/-! Control the tip on the whole shrinking interval, for all real P ≥ 0. -/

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

def topCost (P : ℝ) := tipCost ((P+4)/2) 1024 8

theorem topCost_pos {P : ℝ} (hp : 0≤P) : 0<topCost P := by
  unfold topCost tipCost
  positivity

theorem profile_small {P a r : ℝ} (ha : 0<a) (hr : r∈Ioc 0 a) (hp : 0≤P) :
    profile P (a^8) r ≤ topCost P * a^(4-P) := by
  have h := optimize (show 0<(P+4)/2 by positivity) (show (0:ℝ)<1024 by norm_num)
    (show 0<a^8 by positivity) hr.1 (show 0<8 by decide)
  rw [←rpow_mul_natCast hr.1.le,←rpow_mul_natCast (by positivity),←rpow_natCast_mul ha.le] at h
  push_cast at h
  rw [show -( (P+4)/2)*2= -P-4 by ring,show 8*(-((P+4)/2)/8*2) = -P-4 by ring] at h
  have he (x : ℝ) (hx : 0<x) : x^(4-P) = x^8*x^(-P-4) := by
    rw [←Real.rpow_natCast,←Real.rpow_add hx]
    push_cast
    ring_nf
  rw [profile,he r hr.1,he a ha,decay,←neg_div,mul_assoc,mul_left_comm (topCost P)]
  exact mul_le_mul (pow_le_pow_left₀ hr.1.le hr.2 _) h
    (mul_nonneg (rpow_nonneg hr.1.le _) (exp_nonneg _)) (by positivity)

theorem near_integral {P a : ℝ} (ha : a∈R) (hp : 0≤P) :
    (∫⁻ r in Ioc 0 a, ENNReal.ofReal (profile P (a^8) r)) ≤ ENNReal.ofReal (topCost P*face P a) := by
  have htop := topCost_pos hp
  have ha0 := ha.1
  calc
    _ ≤ ∫⁻ _r in Ioc (0:ℝ) a, ENNReal.ofReal (topCost P*a^(4-P)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ENNReal.ofReal_le_ofReal (profile_small ha.1 hr hp)
    _ = ENNReal.ofReal (topCost P*a^(5-P)) := by
      rw [setLIntegral_const,volume_Ioc,sub_zero,←ENNReal.ofReal_mul (by positivity),mul_assoc,
        ←rpow_add_one ha0.ne',show 4-P+1=5-P by ring]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (power_face ha P) htop.le)

theorem profile_upper {P a : ℝ} (ha : a∈R) (hp : 0≤P) :
    profileIntegral P (a^8) ≤ ENNReal.ofReal ((topCost P + edgeCost P)*face P a) := by
  have hl : (∫⁻ r in Ioc a 1, ENNReal.ofReal (profile P (a^8) r)) ≤ shell P a 1 := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 := ha.1.trans hr.1
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (rpow_nonneg hr0.le _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold decay;positivity)))
  have hf := zero_le_one.trans (face_one ha P)
  rw [profileIntegral,radialMeasure,←Ioc_union_Ioc_eq_Ioc ha.1.le ha.2,add_mul,
    ENNReal.ofReal_add (mul_nonneg (topCost_pos hp).le hf) (mul_nonneg (edge_pos P).le hf)]
  exact (lintegral_union_le _ _ _).trans (add_le_add (near_integral ha hp) (hl.trans (shell_top ha P)))

end UV.AngularWord
