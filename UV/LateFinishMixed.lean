import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Wronskian reduction of the signed mixed-pole transition. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Set Filter

private theorem positive_inside (p : ℝ → ℝ) (hi : IntervalIntegrable p volume (-1) 1)
    (hp : ∀ u ∈ Ioo (-1) 1, 0 ≤ p u) (hs : ∀ u ∈ Ioo 0 1,0<p u) :
    0 < ∫ u in (-1:ℝ)..1,p u := by
  have h : Integrable p (volume.restrict (Ioo (-1) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hi.1
  rw [intervalIntegral.integral_of_le (by norm_num),←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => hp u hu) h).mpr
  have sub : Ioo (0:ℝ) 1 ⊆ Function.support p := fun u hu => (hs _ hu).ne'
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo (by norm_num) le_rfl),
    Real.volume_Ioo]
  norm_num

/-- Here p is the Lebesgue density of f g dν₀, A and B the two weighted
derivative densities (1−u²)f'g dν₀ and (1−u²)fg' dν₀. Their difference is
the normalized Wronskian (2/π)W₀. Use its interior ODE and the two regular
boundary values, and the vanishing integral of the symmetric derivative. -/
theorem mixed_transition {M N κ : ℝ} (hm : 0<M) (hn : 0<N) (hk : 0<κ)
    (p A B : ℝ → ℝ) (hp : ∀ u ∈ Ioo (-1) 1,0<p u)
    (hi : IntervalIntegrable p volume (-1) 1)
    (ia : IntervalIntegrable A volume (-1) 1) (ib : IntervalIntegrable B volume (-1) 1)
    (symm : (∫ u in (-1:ℝ)..1,A u+B u)=0)
    (reg : ContinuousOn (fun u => A u-B u) (Icc (-1) 1))
    (left : A (-1)-B (-1)=0) (right : A 1-B 1=0)
    (ode : ∀ u ∈ Ioo (-1) 1,
      HasDerivAt (fun u => A u-B u) (-((M+N)/κ)*(u*p u)) u) (t : ℝ) :
    let S := ∫ u in (-1:ℝ)..1,p u
    let R := ∫ u in (-1:ℝ)..1,u^2*p u
    let I := (∫ u in (-1:ℝ)..1,A u/M-B u/N)/3
    (-1/(2*κ)< -R/(2*κ*S) ∧ -R/(2*κ*S)<0) ∧
    (I+(M+N)*t*(1/M+1/N)*S/3=0 ↔ t= -R/(2*κ*S)) := by
  intro S R I
  have p₂ := hi.continuousOn_mul (g:=fun u => u^2) (by fun_prop)
  have r : 0<R := positive_inside _ p₂
    (fun u h => mul_nonneg (sq_nonneg _) (hp _ h).le)
    (fun u h => mul_pos (sq_pos_of_pos h.1) (hp u ⟨by linarith [h.1],h.2⟩))
  have b : R<S := by
    have e (u : ℝ) (h : u ∈ Ioo (-1) 1) : 0 < p u - u^2*p u := by
      rw [←one_sub_mul]
      exact mul_pos (by nlinarith [h.1,h.2]) (hp _ h)
    have w := positive_inside _ (hi.sub p₂) (fun u h => (e u h).le)
      (fun u h => e u ⟨by linarith [h.1],h.2⟩)
    rw [intervalIntegral.integral_sub hi p₂] at w
    exact sub_pos.mp w
  have s := r.trans b
  constructor
  · constructor
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=-1) (b:=1) (u:=fun u : ℝ => u) (u':=fun _ => 1) continuousOn_id
    (by rw [uIcc_of_le (by norm_num)]; exact reg)
    (fun x _ => hasDerivAt_id' x)
    (by rw [min_eq_left (by norm_num),max_eq_right (by norm_num)]; exact ode)
    intervalIntegrable_const
    ((hi.continuousOn_mul continuousOn_id).const_mul (-((M+N)/κ)))
  have point (u : ℝ) : u * (-((M+N)/κ) * (u*p u)) = -((M+N)/κ)*(u^2*p u) := by ring
  simp only [id_eq,point,intervalIntegral.integral_const_mul,right,left,mul_zero,zero_sub,sub_zero,one_mul,
    intervalIntegral.integral_sub ia ib] at e
  rw [intervalIntegral.integral_add ia ib] at symm
  change -((M+N)/κ)*R = -((∫ u in (-1:ℝ)..1,A u)-(∫ u in (-1:ℝ)..1,B u)) at e
  have val : I=(M+N)/κ*R*(1/M+1/N)/6 := by
    unfold I
    rw [intervalIntegral.integral_sub (ia.div_const M) (ib.div_const N),
      intervalIntegral.integral_div,intervalIntegral.integral_div]
    have sa : (∫ u in (-1:ℝ)..1,A u)=(M+N)/κ*R/2 := by linarith
    have sb : (∫ u in (-1:ℝ)..1,B u)= -((M+N)/κ*R)/2 := by linarith
    rw [sa,sb]
    ring
  rw [val]
  have f : (M+N)/κ*R*(1/M+1/N)/6+(M+N)*t*(1/M+1/N)*S/3 =
      ((M+N)*(1/M+1/N)*S/3) * (t- -R/(2*κ*S)) := by field_simp; ring
  rw [f,mul_eq_zero,or_iff_right (by positivity),sub_eq_zero]

end UV.LateFinish
