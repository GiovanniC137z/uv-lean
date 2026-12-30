import UV.MixedRadialShift

/-! Both charged exponentials control every inverse power on the initial interval. -/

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

variable {P a t : ℝ}

def cap (P D : ℝ) (n : ℕ) := tipCost ((P+1)/2) D n

theorem cap_pos (hp : 0≤P) {D : ℝ} (hd : 0<D) {n : ℕ} (hn : 0<n) :
    0<cap P D n := by unfold cap tipCost; positivity

theorem power_exp (hp : 0≤P) {D : ℝ} (hd : 0<D) {n : ℕ} (hn : 0<n)
    (ha : 0<a) (hx : x∈Ioc 0 a) :
    x^(-P) * exp (-(a^n)/(D*x^n)) ≤ cap P D n * a^(-P) := by
  have h := optimize (show 0<(P+1)/2 by positivity) hd (pow_pos ha n) hx.1 hn
  rw [←rpow_mul_natCast hx.1.le,←rpow_mul_natCast (by positivity),←rpow_natCast_mul ha.le] at h
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  push_cast at h
  rw [show -((P+1)/2)*2= -P-1 by ring,
    show (n:ℝ)*(-((P+1)/2)/n*2) = -P-1 by field_simp;ring] at h
  have he (r : ℝ) (hr : 0<r) : r^(-P) = r*r^(-P-1) := by
    rw [mul_comm,←rpow_add_one hr.ne',sub_add_cancel]
  rw [he x hx.1,he a ha,mul_assoc,mul_left_comm (cap P D n)]
  exact mul_le_mul hx.2 h (mul_nonneg (rpow_nonneg hx.1.le _) (exp_nonneg _)) ha.le

def tipFactor (P : ℝ) := (cap P 1024 8 + cap P 32 3) / ((2:ℝ)^(-P))

theorem tipFactor_pos (hp : 0≤P) : 0<tipFactor P := by
  unfold tipFactor
  exact div_pos (add_pos (cap_pos hp (by norm_num) (by decide))
    (cap_pos hp (by norm_num) (by decide))) (by positivity)

def major (P u t x : ℝ) := rad P t x * ENNReal.ofReal (env u x)

theorem head_cost (hp : 0≤P) (ht : 0<t) (ha : 0<a) (ha1 : a≤1/8) :
    (∫⁻ x in Ioc 0 a, major P (a^8) t x) ≤ ENNReal.ofReal (tipFactor P) * ann P t a := by
  apply interval_cost ha le_rfl hp ht ha1 (tipFactor_pos hp).le
  intro x hx
  have hx0 := hx.1
  have hr := ret_pos ht hx.1
  rw [major,rad,←ENNReal.ofReal_mul (by positivity),mul_right_comm]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc (tipFactor P),mul_rpow (by norm_num : (0:ℝ)≤2) ha.le,tipFactor,
    ←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have h1 : a≤1 := by linarith
  apply mul_le_mul _ (ret_mono t hx0 hx.2) hr.le (by
    have h2 := cap_pos hp (by norm_num : (0:ℝ)<1024) (by decide : 0<8)
    have := cap_pos hp (by norm_num : (0:ℝ)<32) (by decide : 0<3)
    positivity)
  rw [env,mul_add,add_mul]
  refine add_le_add (power_exp hp (by norm_num) (by decide) ha hx) ?_
  have e := power_exp hp (by norm_num : (0:ℝ)<32) (by decide : 0<3) zero_lt_one
    (show x∈Ioc 0 (1:ℝ) from ⟨hx.1,hx.2.trans h1⟩)
  rw [one_pow,one_rpow] at e
  exact e.trans (mul_le_mul_of_nonneg_left (one_le_rpow_of_pos_of_le_one_of_nonpos ha h1
    (by linarith)) (cap_pos hp (by norm_num) (by decide)).le)

end UV.MixedReturn
