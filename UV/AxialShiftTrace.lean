import UV.AxialDifference
import UV.AxialExponential

/-! Uniform trace norm majorant for the shifted nonzero channels. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

open UV.ExpandedRadialOperator UV.ThermalPair.Duhamel


theorem F_lip (hd : 0 < |d|) (hb : |b| ≤ |d| / 2) :
    |F d-F (d-b)| ≤ (8/5) * |b| * (1/d^2) := by
  let W (v : ℝ) := exp (-(|d| /2)*v)
  have hh : -(|d| /2) < 0 := by linarith
  have hw : IntegrableOn W (Ioi 0) := integrableOn_exp_mul_Ioi hh 0
  have he : (∫ v in Ioi 0,W v) = 2 / |d| := by
    unfold W
    rw [integral_exp_mul_Ioi hh]
    simp
  have hi : IntegrableOn (fun v => price d v-price (d-b) v) (Ioi 0) :=
    (price_int d).sub (price_int _)
  have h : (∫ v in Ioi 0,|price d v-price (d-b) v|) ≤
      (∫ v in Ioi 0, (4 * |b| / |d|)* W v) := by
    apply integral_mono_ae hi.abs (hw.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change 0<v at hv
    have e (x : ℝ) : drop x v = exp (-|x| * (2*v)) := by unfold drop;ring_nf
    rw [price,price,←sub_mul,abs_mul,abs_of_nonneg (tail_nn hv),e,e]
    have hl : tail v ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    refine (mul_le_of_le_one_right (abs_nonneg _) hl).trans ((shift_lip (by positivity) hd hb).trans ?_)
    unfold W
    exact le_of_eq (by ring_nf)
  rw [integral_const_mul,he] at h
  rw [F,F,←mul_sub,←integral_sub (price_int d) (price_int _),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/5)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans h) (by norm_num : (0:ℝ)≤1/5)).trans_eq ?_
  rw [←sq_abs d]
  ring

theorem int_lower {j : ℤ} (hj : j≠0) : 1≤|(j:ℝ)| := by
  exact_mod_cast (Int.one_le_abs hj)

def tailTerm (a : ℝ) (j : ℤ) := if j=0 then 0 else term a j
def weightSum := ∑' j : ℤ, (1:ℝ)/(j:ℝ)^2

theorem tail_estimate {a : ℝ} (ha : |a| ≤ 1/2) :
    Summable (tailTerm a) ∧ (∑' j,|tailTerm a j|) ≤ (8/5)* |a| * weightSum := by
  have he (j : ℤ) : |tailTerm a j| ≤ (8/5)* |a| * (1/(j:ℝ)^2) := by
    by_cases hj : j=0
    · simp [tailTerm,hj]
    rw [tailTerm,if_neg hj,term]
    exact F_lip (by linarith [int_lower hj]) (by linarith [int_lower hj])
  have h := (Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left ((8/5) * |a|)
  have hs := h.of_nonneg_of_le (fun j => abs_nonneg _) he
  refine ⟨summable_abs_iff.mp hs,(hs.tsum_le_tsum he h).trans_eq ?_⟩
  rw [tsum_mul_left,weightSum]

end UV.AxialGreen
