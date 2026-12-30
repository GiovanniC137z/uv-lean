import UV.FermiLengthLaw
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Group.Integral

/-! The convolution of marginal normal densities. The comparison
kernel has an exactly integrable central part and a square-root tail. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.Marginal

def size (x : ℝ) := 1+|x|
def L (x : ℝ) := log (2+|x|)
def f (x : ℝ) := 1/size x
def profile (n : ℕ) (x : ℝ) := (L x)^n / size x

theorem size_ge (x : ℝ) : 1 ≤ size x := le_add_of_nonneg_right (abs_nonneg x)
theorem size_pos (x : ℝ) : 0 < size x := zero_lt_one.trans_le (size_ge x)

theorem log_ge (x : ℝ) : 1/2 ≤ L x := by
  have e := log_le_log (by norm_num : (0:ℝ)<2)
    (le_add_of_nonneg_right (abs_nonneg x))
  exact le_trans (by linarith [Real.log_two_gt_d9]) e

theorem log_pos (x : ℝ) : 0 < L x := lt_of_lt_of_le (by norm_num) (log_ge x)
theorem profile_pos (n : ℕ) (x : ℝ) : 0 < profile n x :=
  div_pos (pow_pos (log_pos x) _) (size_pos x)

theorem harmonic {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => 1/(1+x)) (Ioc 0 r) ∧
    (∫ x in Ioc (0:ℝ) r, 1/(1+x)) = log (1+r) := by
  have h : ContinuousOn (fun x : ℝ => 1/(1+x)) (Icc 0 r) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id) (fun x hx => by
      change 1+x ≠ 0; linarith [hx.1])
  refine ⟨h.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) 1,
    add_zero,integral_one_div,div_one]
  rw [uIcc_of_le (by linarith : 1 ≤ 1+r)]
  exact fun h => (by linarith [h.1])

def split (r x : ℝ) : ℝ :=
  if x ≤ r then (1/r)*(1/(1+x)) else r^(-(1/2):ℝ) * x^(-(3/2):ℝ)
def K (r x : ℝ) := split r |x|

theorem K_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ K r x := by
  unfold K split
  split <;> positivity

theorem K_mass {r : ℝ} (hr : 0 < r) :
    (∫ x, K r x) = 2*((log (1+r)+2)/r) := by
  unfold K
  rw [integral_comp_abs,←Ioc_union_Ioi_eq_Ioi hr.le]
  have hn : EqOn (split r) (fun x => (1/r)*(1/(1+x))) (Ioc 0 r) := by
    intro t ht; rw [split,if_pos ht.2]
  have ht : EqOn (split r) (fun x => r^(-(1/2):ℝ) * x^(-(3/2):ℝ)) (Ioi r) := by
    intro t ht; rw [split,if_neg (not_le.mpr (show r<t from ht))]
  have hi := IntegrableOn.congr_fun ((harmonic hr).1.const_mul (1/r)) hn.symm measurableSet_Ioc
  have ha := IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt
    (by norm_num : (-(3/2):ℝ)< -1) hr).const_mul (r^(-(1/2):ℝ))) ht.symm measurableSet_Ioi
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi ha,
    setIntegral_congr_fun measurableSet_Ioc hn,setIntegral_congr_fun measurableSet_Ioi ht,
    integral_const_mul,integral_const_mul,(harmonic hr).2,
    integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ)< -1) hr]
  have h : r^(-(1/2):ℝ) * r^(-(3/2)+1:ℝ) = r⁻¹ := by
    rw [← rpow_add hr,show (-(1/2):ℝ)+(-(3/2)+1) = -1 by norm_num,rpow_neg_one]
  linear_combination 4*h

theorem K_shift_mass {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (∫ x, K r (s-x)) = 2*((log (1+r)+2)/r) := by
  rw [integral_sub_left_eq_self,K_mass hr]

theorem K_integrable {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Integrable (K r) ∧ Integrable (fun x => K r (s-x)) := by
  have h : 2*((log (1+r)+2)/r) ≠ 0 :=
    (show 0 < 2*((log (1+r)+2)/r) from by
      have he := Real.log_pos (show 1 < 1+r by linarith)
      positivity).ne'
  exact ⟨by by_contra h';exact h ((K_mass hr).symm.trans (integral_undef h')),
    by by_contra h';exact h ((K_shift_mass hr s).symm.trans (integral_undef h'))⟩

end UV.Marginal
