import UV.ChargedScalarDrift

/-! Second moment and survival from two quadratic barriers. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

def loss (J : AngularCharge) (r : ℝ) := 16/r^2 + 256*((J:ℤ):ℝ)^2/r^8

theorem parabola (a b r : ℝ) :
    (∀ x, HasDerivAt (fun y => a*(y-r)^2+b) (2*a*(x-r)) x) ∧
    (∀ x, HasDerivAt (fun y => 2*a*(y-r)) (2*a) x) := by
  constructor <;> intro x
  · convert ((((hasDerivAt_id' x).sub_const r).pow 2).const_mul a).add_const b using 1
    norm_num;ring
  · simpa only [mul_one] using ((hasDerivAt_id' x).sub_const r).const_mul (2*a)

variable {J : AngularCharge} (b : ChargedBasis J) {t r : ℝ}

theorem second_moment (ht : 0<t) (hr : r∈Ioc 0 1) :
    (∫ x, (data b).heatKernel t r x*(x-r)^2 ∂radialMeasure) ≤ 2*t := by
  obtain ⟨h1,h2⟩ := parabola 1 0 r
  have h : Majorant (potential (3*angularScale J))
      (fun x => 1*(x-r)^2+0) (fun x => 2*1*(x-r)) 2 := by
    refine ⟨by fun_prop,by positivity,by positivity,by norm_num,fun x _ => h1 x,fun x _ =>
      ⟨_,h2 x,?_⟩⟩
    exact (mul_one (2:ℝ)).le.trans (le_add_of_nonneg_right
      (mul_nonneg (UV.RadialHeatOrder.charged_potential_nonnegative _ _) (by positivity)))
  simpa [mul_comm] using drift b h ht hr

theorem potential_cover (J : AngularCharge) {x r : ℝ} (hr : 0<r) (h : r/2≤x) :
    potential (3*angularScale J) x ≤ 8/r^2+256*((J:ℤ):ℝ)^2/r^8 := by
  rw [potential,show 3*angularScale J = |((J:ℤ):ℝ)| by unfold angularScale;ring,sq_abs]
  have hp := half_pos hr
  apply add_le_add
  · apply (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (pow_pos hp 2)
      (pow_le_pow_left₀ hp.le h 2)).trans_eq
    ring
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hp 8) (pow_le_pow_left₀ hp.le h 8)).trans_eq
  ring

theorem majorant_tip (J : AngularCharge) (hr : r∈Ioc 0 (1/2)) :
    Majorant (potential (3*angularScale J)) (fun x => 4/r^2*(x-r)^2+(-1))
      (fun x => 2*(4/r^2)*(x-r)) (loss J r) := by
  obtain ⟨h1,h2⟩ := parabola (4/r^2) (-1) r
  have hp := hr.1
  refine ⟨by fun_prop,?_,?_,by unfold loss;positivity,fun x _ => h1 x,
    fun x _ => ⟨_,h2 x,?_⟩⟩
  · field_simp; nlinarith
  · field_simp; nlinarith [hr.2]
  have hv := UV.RadialHeatOrder.charged_potential_nonnegative (angularScale J) x
  by_cases hx : r/2≤x
  · have hh := potential_cover J hp hx
    have hq := mul_nonneg hv (show 0≤ 4/r^2*(x-r)^2 by positivity)
    unfold loss; simp only [div_eq_mul_inv] at hh hq ⊢; linarith only [hh,hq]
  · have hq : 0≤4/r^2*(x-r)^2+(-1) := by field_simp; nlinarith [not_le.mp hx]
    have h8 : 0 ≤ 256*((J:ℤ):ℝ)^2/r^8 := by positivity
    unfold loss
    apply le_add_of_le_of_nonneg _ (mul_nonneg hv hq)
    apply le_add_of_le_of_nonneg _ h8
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)


theorem row_cont {ι : Type*} (d : RadialHeatData ι) (ht : 0<t) (r : ℝ) :
    Continuous (d.heatKernel t r) :=
  (d.heatKernel_continuous ht).comp (f:=fun x : ℝ => (r,x)) (continuous_const.prodMk continuous_id)

theorem interval_int {f : ℝ → ℝ} (hf : Continuous f) : Integrable f radialMeasure :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem row_lower (ht : 0<t) (hr : r∈Ioc 0 (1/2)) :
    1 - t*loss J r ≤ survival (data b) t r := by
  have hr1 : r∈Ioc (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  have h := drift b (majorant_tip J hr) ht hr1
  let K := (data b).heatKernel t r
  have hk : Continuous K := row_cont _ ht r
  have h1 : Integrable (fun x => K x * (4/r^2*(x-r)^2)) radialMeasure := interval_int
    (hk.mul (by fun_prop))
  have h0 : 0 ≤ ∫ x, K x * (4/r^2*(x-r)^2) ∂radialMeasure := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
    exact mul_nonneg ((data b).heatKernel_nonnegative ht r hr1 x hx) (by positivity)
  change (∫ x, K x*(4/r^2*(x-r)^2+(-1)) ∂radialMeasure) ≤ _ at h
  simp only [mul_add,mul_neg_one,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_add] at h
  rw [integral_add h1 (show Integrable (fun x => -K x) radialMeasure from (interval_int hk).neg),integral_neg] at h
  change _ ≤ ∫ x, K x ∂radialMeasure
  linarith only [h,h0]

end UV.ChargedSurvival
