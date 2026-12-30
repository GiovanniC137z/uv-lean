import UV.MixedAnnulus

/-! A genuine finite radial integral above a positive lower limit, with uniform shell estimates. -/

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

variable {a d t P : ℝ}

def rad (P t x : ℝ) := ENNReal.ofReal (x^(-P)*ret t x)

def ann (P t a : ℝ) := ∫⁻ x in Ioc a (1/4), rad P t x

theorem rad_meas (P t : ℝ) : Measurable (rad P t) := by
  unfold rad ret
  fun_prop

theorem ret_mono (t : ℝ) (hx : 0<x) (h : x≤d) : ret t x≤ret t d :=
  min_le_min le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le h _) (sq_nonneg _))

theorem ann_finite (hp : 0≤P) (t : ℝ) (ha : 0<a) : ann P t a < ⊤ := by
  have hh : ann P t a ≤ ∫⁻ _x in Ioc a ((1:ℝ)/4), ENNReal.ofReal (a^(-P)) := by
    apply setLIntegral_mono' measurableSet_Ioc
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hx0 := ha.trans hx.1
    exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans
      (rpow_le_rpow_of_nonpos ha hx.1.le (by linarith))
  rw [setLIntegral_const,volume_Ioc] at hh
  exact hh.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem ann_piece (hp : 0≤P) (ht : 0<t) (hd : 0<d) (ha : a≤d) (hd1 : d≤1/8) :
    ENNReal.ofReal ((2*d)^(-P)*ret t d*d) ≤ ann P t a := by
  have hr := ret_pos ht hd
  have he : ENNReal.ofReal ((2*d)^(-P)*ret t d*d) =
      ∫⁻ _x in Ioc d (2*d), ENNReal.ofReal ((2*d)^(-P)*ret t d) := by
    rw [setLIntegral_const,volume_Ioc,show 2*d-d=d by ring,ENNReal.ofReal_mul (by positivity)]
  rw [he]
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc ha (by linarith : 2*d ≤ 1/4)))
  apply setLIntegral_mono' measurableSet_Ioc
  intro x hx
  have hx0 := hd.trans hx.1
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (rpow_le_rpow_of_nonpos hx0 hx.2 (by linarith)) (ret_mono t hd hx.1.le)
    hr.le (by positivity))

theorem ann_base (hp : 0≤P) (ht : 0<t) (ha : a≤1/8) (ht1 : t≤1) :
    ENNReal.ofReal (((1:ℝ)/4)^(-P)*((1:ℝ)/8)^4*(1/8)) ≤ ann P t a := by
  apply le_trans _ (ann_piece hp ht (by norm_num : (0:ℝ)<1/8) ha le_rfl)
  apply ENNReal.ofReal_le_ofReal
  rw [show 2*((1:ℝ)/8)=1/4 by norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_min (by norm_num) (le_div_self (by norm_num) (by positivity) (pow_le_one₀ ht.le ht1)))
    (by positivity)) (by positivity)

end UV.MixedReturn
