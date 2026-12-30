import UV.FermiLengthLaw
import UV.FermiAngleLog

/-! The two integrals in the normalized critical partition, with the
determinant switched on (d = 1) or off (d = 0). -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace UV.Length

def logWeight (h c m d l θ : ℝ) :=
  -c*l - c4 h*(2-cos θ)/l^4 + d*logTrace h l m θ
def law (h c m d θ l : ℝ) := l^(-(1/2):ℝ) * exp (logWeight h c m d l θ)
def score (h m d l θ : ℝ) := -(c4 h*sin θ)/l^4 + d*angularFirst h l m θ
def curvature (h m d l θ : ℝ) := -(c4 h*cos θ)/l^4 + d*angularSecond h l m θ
def first (h c m d θ l : ℝ) := law h c m d θ l * score h m d l θ
def second (h c m d θ l : ℝ) :=
  law h c m d θ l * (score h m d l θ ^ 2 + curvature h m d l θ)

theorem law_positive (h c m d θ : ℝ) {l : ℝ} (hl : 0 < l) :
    0 < law h c m d θ l := mul_pos (rpow_pos_of_pos hl _) (exp_pos _)

theorem law_bound {h l m d : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (hd : d ≤ 1)
    (c θ : ℝ) :
    law h c m d θ l ≤ envelope c (margin h m) (growth h m) (-(1/2)) l := by
  have h4 := leading_pos hh
  have h2 := mass_pos hh hm
  have hn := winding_nonnegative hh
  have base : c4 h/l^4 ≤ c4 h*(2-cos θ)/l^4 := by
    gcongr
    exact le_mul_of_one_le_right h4.le (by linarith [cos_le_one θ])
  have d0 := mul_le_of_le_one_left (log_nonnegative h l m θ) hd
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rpow_nonneg hl.le _)
  unfold logWeight growth
  rcases le_total l 1 with e|e
  · have b := (le_abs_self _).trans (uniform_expansion hh hl hm.le θ)
    have i := div_le_div_of_nonneg_right (min_le_right (c4 h) (c2 h m)) (sq_nonneg l)
    unfold margin
    linarith [mul_le_of_le_one_left hn e]
  have small := length_antitone hh zero_lt_one e m θ
  have b := (le_abs_self _).trans (uniform_expansion hh zero_lt_one hm.le θ)
  have i : margin h m/l^2 ≤ c2 h m :=
    (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg l)).trans
      (div_le_self h2.le (one_le_pow₀ e))
  have p := (div_pos h4 (pow_pos hl 4))
  norm_num at b
  linarith

theorem law_derivatives {h l m : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (c d θ : ℝ) :
    HasDerivAt (fun y => law h c m d y l) (first h c m d θ l) θ ∧
    HasDerivAt (fun y => first h c m d y l) (second h c m d θ l) θ := by
  have D := log_derivatives hh hl hm θ
  have hb : HasDerivAt (logWeight h c m d l) (score h m d l θ) θ := by
    convert ((hasDerivAt_const θ (-c*l)).sub
      ((((Real.hasDerivAt_cos θ).const_sub 2).const_mul (c4 h)).div_const (l^4))).add
      (D.1.const_mul d) using 1
    simp only [score,neg_neg]
    ring
  have hs : HasDerivAt (score h m d l) (curvature h m d l θ) θ := by
    exact ((((Real.hasDerivAt_sin θ).const_mul (c4 h)).neg).div_const (l^4)).add (D.2.1.const_mul d)
  have hf : HasDerivAt (fun y => law h c m d y l) (first h c m d θ l) θ := by
    convert hb.exp.const_mul (l^(-(1/2):ℝ)) using 1
    simp only [first,law,mul_assoc]
  refine ⟨hf,?_⟩
  convert hf.fun_mul hs using 1
  unfold first second
  ring

theorem score_bound {h l m d : ℝ} (hh : 0 < h) (hl : 0 < l) (hm : 0 < m)
    (hd : d ∈ Icc (0:ℝ) 1) (θ : ℝ) :
    ‖score h m d l θ‖ ≤ c4 h/l^4+l*angleBound h m ∧
    ‖curvature h m d l θ‖ ≤ c4 h/l^4+l*angleBound h m := by
  have hd' : ‖d‖ ≤ 1 := by rw [norm_of_nonneg hd.1]; exact hd.2
  have b {x y : ℝ} (hx : |x| ≤ 1) (hy : ‖y‖ ≤ l*angleBound h m) :
      ‖-(c4 h*x)/l^4 + d*y‖ ≤ c4 h/l^4+l*angleBound h m := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div,norm_neg,norm_mul,norm_of_nonneg (leading_pos hh).le,norm_eq_abs,
        norm_of_nonneg (by positivity : 0 ≤ l^4)]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (leading_pos hh).le hx)
        (by positivity)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd').trans hy
  exact ⟨b (abs_sin_le_one θ) (log_derivatives hh hl hm θ).2.2.1,
    b (abs_cos_le_one θ) (log_derivatives hh hl hm θ).2.2.2⟩

end UV.Length
