import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Integration of the manuscript's cited unit-charge, equal-helicity
Born differential cross section in the physical pair rest frame. -/
noncomputable section
namespace UV.HelicityCut
open Real MeasureTheory Set
open scoped Interval

def rapidity (b : ℝ) := (log (1+b)-log (1-b))/2

private theorem rapidity_deriv {b : ℝ} (lo : -1<b) (hi : b<1) :
    HasDerivAt rapidity (1/(1-b^2)) b := by
  have plus := ((hasDerivAt_id b).const_add 1).log (show 1+b≠0 by linarith)
  have minus := ((hasDerivAt_id b).const_sub 1).log (show 1-b≠0 by linarith)
  convert (plus.sub minus).div_const 2 using 1
  have d : 1-b^2≠0 := by nlinarith [mul_pos (by linarith : 0<1-b) (by linarith : 0<1+b)]
  dsimp; field_simp [d,show 1+b≠0 by linarith,show 1-b≠0 by linarith]; ring

def angular (b z : ℝ) := b*(1-b^4)/(1-b^2*z^2)^2

def spinFactor (b : ℝ) := b*(1+b^2)+(1-b^4)*rapidity b

theorem angular_integral {b : ℝ} (hb : 0<b) (hb' : b<1) :
    (∫ z in (-1:ℝ)..1,angular b z)=spinFactor b := by
  let F := fun z : ℝ => (1-b^4)/2*(b*z/(1-(b*z)^2)+rapidity (b*z))
  have rad {z : ℝ} (h : z∈uIcc (-1:ℝ) 1) : -1<b*z ∧ b*z<1 := by
    rw [uIcc_of_le (by norm_num)] at h
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h.1 hb.le],by nlinarith [mul_le_mul_of_nonneg_left h.2 hb.le]⟩
  have d (z : ℝ) (h : z∈uIcc (-1:ℝ) 1) : HasDerivAt F (angular b z) z := by
    obtain ⟨lo,hi⟩ := rad h
    have den : 0<1-(b*z)^2 := by nlinarith [mul_pos (by linarith : 0<1+b*z) (by linarith : 0<1-b*z)]
    have lin := (hasDerivAt_id z).const_mul b
    convert ((lin.div ((lin.pow 2).const_sub 1) den.ne').add ((rapidity_deriv lo hi).comp z lin)).const_mul ((1-b^4)/2) using 1
    dsimp [angular]; rw [←mul_pow]; field_simp [den.ne']; ring
  have c : ContinuousOn (angular b) (uIcc (-1:ℝ) 1) := by
    unfold angular; apply continuousOn_const.div (by fun_prop)
    intro z h; obtain ⟨lo,hi⟩ := rad h
    have : 0<1-(b*z)^2 := by nlinarith [mul_pos (by linarith : 0<1+b*z) (by linarith : 0<1-b*z)]
    rw [←mul_pow]; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable (μ:=volume))]
  dsimp [F,spinFactor,rapidity]
  simp only [mul_one,mul_neg_one,neg_sq,sub_neg_eq_add]
  have n : 1-b^2≠0 := by nlinarith [mul_pos (by linarith : 0<1-b) (by linarith : 0<1+b)]
  field_simp; ring

def shape (δ : ℝ) := spinFactor (sqrt (1-δ))

theorem shape_derivative {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) :
    let b := sqrt (1-δ)
    HasDerivAt shape (2*b^2*rapidity b-2*b-1/b) δ := by
  intro b
  have bp : 0<b := sqrt_pos.mpr (by linarith)
  have b2 : b^2=1-δ := sq_sqrt (by linarith)
  have hp : b<1 := by nlinarith
  have den : 1-b^2≠0 := by linarith
  have db := ((hasDerivAt_id δ).const_sub 1).sqrt (by dsimp; linarith)
  have ds := ((hasDerivAt_id b).mul (((hasDerivAt_id b).pow 2).const_add 1)).add
    ((((hasDerivAt_id b).pow 4).const_sub 1).mul (rapidity_deriv (by linarith) hp))
  convert ds.comp δ db using 1
  dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, id_eq]; change _ = _ * (-1/(2*b))
  field_simp [den,bp.ne']; ring

theorem positive_shape {δ : ℝ} (hδ : 0<δ) (hd : δ<1) : 0<shape δ := by
  let b := sqrt (1-δ)
  have bp : 0<b := sqrt_pos.mpr (by linarith)
  have b2 : b^2=1-δ := sq_sqrt (by linarith)
  have one : b<1 := by nlinarith
  have atan : 0<rapidity b := by
    unfold rapidity
    have := Real.log_lt_log (show 0<1-b by linarith) (show 1-b<1+b by linarith)
    linarith
  have b4 : b^4<1 := by simpa using pow_lt_one₀ bp.le one (by decide : 4≠0)
  exact add_pos (mul_pos bp (by positivity)) (mul_pos (sub_pos.mpr b4) atan)

end UV.HelicityCut
