import UV.MixedTails

/-! The long outer interval costs a constant. No infrared or endpoint cutoff is imposed. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.MixedReturn

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

open UV.ChargedBridge UV.NeutralGaussian
variable {j : AngularCharge} (b : ChargedBasis j) {u v x : ℝ}

open UV.AngularWord
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {P t a : ℝ}

theorem major_meas (P u t : ℝ) : Measurable (major P u t) := by
  unfold major env
  exact (rad_meas _ _).mul (by fun_prop)

theorem env_bound (hu : 0<u) (hx : 0<x) : env u x ≤ 2 := by
  rw [env]
  conv_rhs => rw [show (2:ℝ)=1+1 by norm_num]
  exact add_le_add (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))

theorem outer_cost (hp : 0≤P) (ht : 0<t) (ha1 : a≤1/8) (ht1 : t≤1) (hu : 0<u) :
    (∫⁻ x in Ioc (1/4) 1, major P u t x) ≤ ENNReal.ofReal 65536 * ann P t a := by
  calc
    _ ≤ ∫⁻ _x in Ioc ((1:ℝ)/4) 1, ENNReal.ofReal (((1:ℝ)/4)^(-P)*2) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      have hx0 := lt_trans (by norm_num : (0:ℝ)<1/4) hx.1
      have hr := ret_pos ht hx0
      rw [major,rad,←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul ((mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
        (rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (neg_nonpos.mpr hp)))
        (env_bound hu hx0) (env_pos _ _).le (by positivity)
    _ ≤ _ := by
      rw [setLIntegral_const,volume_Ioc,←ENNReal.ofReal_mul (by positivity)]
      apply le_trans _ (mul_le_mul' le_rfl (ann_base hp ht ha1 ht1))
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith [show (0:ℝ)<((1:ℝ)/4)^(-P) by positivity]

def annCost (P : ℝ) := tipFactor P + (2 + 65536)

theorem annCost_pos (hp : 0≤P) : 0<annCost P := by
  have := tipFactor_pos hp
  unfold annCost
  positivity

theorem all_cost (hp : 0≤P) (ht : 0<t) (ha : 0<a) (ha1 : a≤1/8) (ht1 : t≤1) :
    (∫⁻ x, major P (a^8) t x ∂μ) ≤ ENNReal.ofReal (annCost P) * ann P t a := by
  have hu := pow_pos ha 8
  have hm : (∫⁻ x in Ioc a (1/4), major P (a^8) t x) ≤ ENNReal.ofReal 2 * ann P t a := by
    rw [ann,←lintegral_const_mul _ (rad_meas P t)]
    apply setLIntegral_mono' measurableSet_Ioc
    intro x hx
    rw [major,mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (env_bound hu (ha.trans hx.1))) le_rfl
  rw [radialMeasure,←Ioc_union_Ioc_eq_Ioc ha.le (by linarith : a≤1),
    ←Ioc_union_Ioc_eq_Ioc (by linarith : a≤1/4) (by norm_num : (1:ℝ)/4≤1),
    annCost,ENNReal.ofReal_add (tipFactor_pos hp).le (by norm_num),
    ENNReal.ofReal_add (by norm_num : (0:ℝ)≤2) (by norm_num),add_mul,add_mul]
  exact (lintegral_union_le _ _ _).trans (add_le_add (head_cost hp ht ha ha1)
    ((lintegral_union_le _ _ _).trans (add_le_add hm (outer_cost hp ht ha1 ht1 hu))))

end UV.MixedReturn
