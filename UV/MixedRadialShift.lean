import UV.MixedRadial

/-! Recovering the full lower endpoint only costs a fixed factor. The comparison uses two neighboring shells and is independent of the competing heat scale. -/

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

variable {P a t z : ℝ}

def shiftCost (P z : ℝ) := ((2*z)^(-P))⁻¹ + 1

theorem shift_pos (P : ℝ) (hz : 0<z) : 0<shiftCost P z := by
  unfold shiftCost
  positivity

theorem interval_cost {d : ℝ} (hd : 0<d) (ha : 0≤a) (hp : 0≤P)
    (ht : 0<t) (hd1 : d≤1/8) {f : ℝ → ℝ≥0∞} {B : ℝ} (hb : 0≤B)
    (hf : ∀ x∈Ioc a d, f x ≤ ENNReal.ofReal (B*((2*d)^(-P)*ret t d))) :
    (∫⁻ x in Ioc a d, f x) ≤ ENNReal.ofReal B * ann P t d := by
  have hr := ret_pos ht hd
  apply le_trans (b:=∫⁻ _x in Ioc a d, ENNReal.ofReal (B*((2*d)^(-P)*ret t d)))
    (setLIntegral_mono' measurableSet_Ioc hf)
  rw [setLIntegral_const,volume_Ioc,ENNReal.ofReal_mul hb,mul_assoc]
  apply mul_le_mul' le_rfl
  apply le_trans _ (ann_piece hp ht hd le_rfl hd1)
  rw [ENNReal.ofReal_mul (by positivity : 0≤(2*d)^(-P)*ret t d)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (sub_le_self _ ha))

theorem move_endpoint (hp : 0≤P) (ht : 0<t) (ha : 0<a) (hz : 1≤z)
    (hs : z*a≤1/8) :
    ann P t a ≤ ENNReal.ofReal (shiftCost P z)*ann P t (z*a) := by
  have hz0 := zero_lt_one.trans_le hz
  have hd : 0<z*a := by positivity
  have h : a≤z*a := le_mul_of_one_le_left ha.le hz
  unfold shiftCost
  rw [ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_one,add_mul,one_mul]
  unfold ann
  rw [←Ioc_union_Ioc_eq_Ioc h (by linarith : z*a≤1/4)]
  apply (lintegral_union_le _ _ _).trans
  refine add_le_add ?_ le_rfl
  apply interval_cost hd ha.le hp ht hs (by positivity)
  intro x hx
  rw [←mul_assoc,←mul_assoc,Real.mul_rpow (by positivity : (0:ℝ)≤2*z) ha.le,inv_mul_cancel_left₀
    (by positivity)]
  have hx0 := ha.trans hx.1
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (rpow_le_rpow_of_nonpos ha hx.1.le (by linarith))
    (ret_mono t hx0 hx.2) (ret_pos ht hx0).le (by positivity))

end UV.MixedReturn
