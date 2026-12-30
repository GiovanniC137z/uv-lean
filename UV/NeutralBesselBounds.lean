import UV.NeutralBessel

/-! A two-sided estimate retaining the endpoint power in the Gaussian kernel. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

private theorem compare {f g f' g' : ℝ → ℝ} (hf : ∀ x,HasDerivAt f (f' x) x)
    (hg : ∀ x,HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0) {q : ℝ} (hq : 0≤q)
    (hfg : ∀ x∈Icc 0 q,f' x ≤ g' x) : f q ≤ g q := by
  have hm : MonotoneOn (fun x => g x - f x) (Icc 0 q) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => g' x - f' x) (convex_Icc _ _)
      (fun x _ => ((hg x).sub (hf x)).continuousAt.continuousWithinAt)
      (fun x _ => ((hg x).sub (hf x)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hfg x (interior_subset hx)))
  exact sub_nonneg.mp ((sub_nonneg.mpr h0).trans (hm (left_mem_Icc.mpr hq) (right_mem_Icc.mpr hq) hq))

private theorem cubic (c x : ℝ) :
    HasDerivAt (fun t : ℝ => 2/3*c*t^3) (2*c*x^2) x := by
  convert ((hasDerivAt_id' x).pow 3).const_mul (2/3*c) using 1
  norm_num
  ring

private theorem quadratic (c x : ℝ) :
    HasDerivAt (fun t : ℝ => 2*c*t^2) (4*x*c) x := by
  convert ((hasDerivAt_id' x).pow 2).const_mul (2*c) using 1
  norm_num
  ring

theorem B_growth {q : ℝ} (hq : 0<q) :
    2/3*exp (-2*q)*q^2 ≤ B q ∧ B q ≤ 2/3*q^2 := by
  rw [B_eq hq.ne',le_div_iff₀ hq,div_le_iff₀ hq]
  rw [mul_assoc _ (q^2) q,←pow_succ,mul_assoc _ (q^2) q]
  constructor
  · apply compare (cubic (exp (-2*q))) D_der (by simp) hq.le
    intro x hx
    apply compare (quadratic (exp (-2*q))) E_der (by simp) hx.1
    intro t ht
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hx.2,ht.2])) (by linarith [ht.1])
  rw [←mul_one (2/3:ℝ)]
  apply compare D_der (cubic 1) (by simp) hq.le
  intro x hx
  apply compare E_der (quadratic 1) (by simp) hx.1
  intro t ht
  exact mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by linarith [ht.1])) (by linarith [ht.1])

def base : ℝ := exp (-4)/2

theorem base_pos : 0<base := by unfold base; positivity

theorem B_bounds {q : ℝ} (hq : 0<q) :
    base * min 1 (q^2) ≤ B q ∧ B q ≤ 2*min 1 (q^2) := by
  obtain ⟨h₁,h₂⟩ := B_growth hq
  constructor
  · by_cases h : q≤2
    · apply le_trans _ h₁
      apply mul_le_mul _ (min_le_right _ _) (by positivity) (by positivity)
      unfold base
      linarith [exp_le_exp.mpr (show (-4:ℝ)≤ -2*q by linarith),exp_pos (-4)]
    rw [B_eq hq.ne',le_div_iff₀ hq,D]
    have hle : base * min 1 (q^2) ≤ 1/2 := by
      apply le_trans (mul_le_of_le_one_right base_pos.le (min_le_left _ _))
      exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by norm_num)) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hle hq.le,
      show 0<(q+1)*exp (-2*q) by positivity]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
  refine le_min ?_ (by nlinarith)
  rw [B_eq hq.ne',div_le_iff₀ hq,D]
  have he := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (show -2*q≤0 by linarith)) (show 0≤q+1 by linarith)
  linarith

end UV.NeutralGaussian
