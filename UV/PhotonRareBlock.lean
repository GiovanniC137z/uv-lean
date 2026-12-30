import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Rare-event conditional photon block. The displayed quadratic identity
is pointwise for every law including the whitened standard Gaussian. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace UV.PhotonRare
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H]

def tail (d R : ℝ) (y : H) :=
  if R < ‖y‖^2 then (‖y‖^2-d)*‖y‖^2 else 0

def h (μ : Measure H) (d R c : ℝ) (y : H) :=
  (if R < ‖y‖^2 then 2*d*c else 0)/(∫ z,tail d R z ∂μ)

def t (μ : Measure H) (d R c : ℝ) :=
  (d*c - ∫ z,h μ d R c z ∂μ)/(d-1)

def proj (y x : H) := (⟪y,x⟫/‖y‖^2) • y
def L (μ : Measure H) (d R c : ℝ) (y x : H) :=
  h μ d R c y • proj y x + t μ d R c • (x-proj y x)

omit [BorelSpace H] in
theorem quadratic (μ : Measure H) (d R c : ℝ) (y : H) :
    ⟪y,L μ d R c y y⟫ = ‖y‖^2*h μ d R c y := by
  have hh : proj y y = y := by
    by_cases he : y=0
    · simp [he,proj]
    rw [proj,real_inner_self_eq_norm_sq,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr he)),one_smul]
  rw [L,hh,sub_self,smul_zero,add_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,mul_comm]

omit [InnerProductSpace ℝ H] in
theorem positive (μ : Measure H) {d R c : ℝ} (hd : 2 ≤ d) (hR : d+3<R) (hc : 0<c) :
    (∀ y,h μ d R c y ≥ 0) ∧ (∫ y,h μ d R c y ∂μ) ≤ 2*d*c/(R*(R-d)) ∧
    0<t μ d R c := by
  have dp : 0<d := by linarith
  have rp : 0<R := by linarith
  have rd : 0<R-d := by linarith
  let Q := ∫ z,tail d R z ∂μ
  have hn (z : H) : 0 ≤ tail d R z := by
    unfold tail
    split
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact le_rfl
  have hq : 0 ≤ Q := integral_nonneg hn
  have hm (y) : h μ d R c y ≥ 0 := by
    apply div_nonneg _ hq
    split <;> positivity
  let b := 2*d*c/(R*(R-d))
  have hh : (∫ y,h μ d R c y ∂μ) ≤ b := by
    rcases hq.eq_or_lt with he|he
    · unfold Q at he
      simp only [h,←he,div_zero,integral_zero]
      unfold b
      positivity
    have hi : Integrable (tail d R) μ := Integrable.of_integral_ne_zero he.ne'
    have hj := (hi.const_mul b).div_const Q
    have ht (y) : h μ d R c y ≤ b*tail d R y/Q := by
      apply div_le_div_of_nonneg_right _ he.le
      unfold tail
      split
      · rename_i hy
        have hb : 0≤b := by unfold b; positivity
        have hx := mul_le_mul (show R-d ≤ ‖y‖^2-d by linarith) hy.le rp.le (by linarith)
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hb)
        exact le_of_eq (by unfold b;field_simp)
      · simp
    have ha : Integrable (h μ d R c) μ := by
      have hf : Measurable (h μ d R c) :=
        (Measurable.ite (measurableSet_lt measurable_const (measurable_id'.norm.pow_const 2))
          measurable_const measurable_const).div measurable_const
      refine hj.mono' hf.aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (hm y)]
      exact ht y
    refine (integral_mono ha hj ht).trans_eq ?_
    rw [integral_div,integral_const_mul]
    exact mul_div_cancel_right₀ b he.ne'
  refine ⟨hm,hh,div_pos (sub_pos.mpr (hh.trans_lt ?_)) (by linarith)⟩
  unfold b
  rw [div_lt_iff₀ (by positivity)]
  have hw : 2 < R*(R-d) := by nlinarith
  nlinarith [mul_pos (mul_pos dp hc) (sub_pos.mpr hw)]

theorem nonnegative (μ : Measure H) {d R c : ℝ} (hd : 2 ≤ d) (hR : d+3<R)
    (hc : 0<c) (y x : H) : 0 ≤ ⟪x,L μ d R c y x⟫ := by
  obtain ⟨hp,_,ht⟩ := positive μ hd hR hc
  have hu : 0 ≤ ⟪x,proj y x⟫ := by
    rw [proj,real_inner_smul_right,real_inner_comm y x,div_mul_eq_mul_div,←sq]
    positivity
  have hv : 0 ≤ ⟪x,x-proj y x⟫ := by
    by_cases hy : y=0
    · simp [hy,proj,real_inner_self_eq_norm_sq]
    rw [inner_sub_right,real_inner_self_eq_norm_sq,proj,real_inner_smul_right,real_inner_comm y x,
      div_mul_eq_mul_div,←sq,sub_nonneg,div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy))]
    have hn := norm_inner_le_norm (𝕜:=ℝ) x y
    rw [← mul_pow,← sq_abs,real_inner_comm x y]
    exact pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [L,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact add_nonneg (mul_nonneg (hp _) hu) (mul_nonneg ht.le hv)

end UV.PhotonRare
