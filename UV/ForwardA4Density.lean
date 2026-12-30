import UV.ForwardA4Slice

/-! Full L¹ pushforward against bounded tests and exact product-space L² norm. -/
noncomputable section
namespace UV.ForwardDensity
open MeasureTheory Set Real

variable {n : ℕ} {g : V → ℝ}

theorem power_total {F : ℝ × V → ℝ} (hm : Measurable F)
    (hp : ∀ t,0<t → ∀ x, 0≤F (t,x))
    (hi : ∀ t,0<t → Integrable (fun x => F (t,x)))
    {a b : ℝ} (hb : -1<b)
    (he : ∀ t,0<t → (∫ x,F (t,x)) = a*t^b) :
    Integrable F law ∧ (∫ tx,F tx ∂law) = a/(b+1) := by
  have hm' : IntegrableOn (fun t => a*t^b) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hb).const_mul a
  have h : Integrable F law := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hi t ht.1
    · refine hm'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [←he t ht.1]
      exact integral_congr_ae (ae_of_all _ (fun x => (norm_of_nonneg (hp t ht.1 x)).symm))
  refine ⟨h,?_⟩
  rw [law,integral_prod _ h]
  change (∫ t in Ioo (0:ℝ) 1, ∫ x,F (t,x)) = _
  have h' : 0 < b+1 := by linarith
  rw [setIntegral_congr_fun measurableSet_Ioo (g:=fun t => a*t^b) (fun t ht => he t ht.1),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,integral_rpow (Or.inl hb),zero_rpow h'.ne',one_rpow]
  ring

theorem norm_square (hn : 3≤n) (hm : Measurable g) (hi : Integrable (fun y => g y^2)) :
    Integrable (fun tx => f n g tx^2) law ∧
    (∫ tx, f n g tx^2 ∂law) = (n:ℝ)^2/(2*n-4)*(∫ y,g y^2) := by
  have h : (3:ℝ)≤n := by exact_mod_cast hn
  have hp : (-1:ℝ)<2*(n:ℝ)-5 := by linarith
  rw [show (n:ℝ)^2/(2*n-4)*(∫ y,g y^2) =
    ((n:ℝ)^2*(∫ y,g y^2))/(2*(n:ℝ)-5+1) by rw [div_mul_eq_mul_div];congr 1;ring]
  refine power_total (by unfold f;fun_prop) (fun _ _ _ => sq_nonneg _) ?_ hp ?_
  · intro t ht
    simp only [f,mul_pow]
    exact ((integrable_comp_smul_iff volume (fun y => g y^2) (inv_ne_zero ht.ne')).2 hi).const_mul _
  · intro t ht
    rw [square _ _ ht]
    ring

theorem density (hn : 3≤n) (hm : Measurable g) (hi : Integrable g)
    (hp : ∀ y,0≤g y) (h : ℝ × V → ℝ) (mh : Measurable h)
    (bh : ∀ x, ‖h x‖≤1) :
    Integrable (fun tx => f n g tx*h tx) law ∧
    (∫ tx,f n g tx*h tx ∂law) =
    ∫ t in Ioo (0:ℝ) 1,(n:ℝ)*t^((n:ℝ)-1)*(∫ y,g y*h (t,t • y)) := by
  have h' : (3:ℝ)≤n := by exact_mod_cast hn
  have h1 := power_total (F:=f n g) (b:=(n:ℝ)-1) (a:=(n:ℝ)*(∫ y,g y))
    (by unfold f;fun_prop) (fun t ht x => mul_nonneg (by positivity) (hp _))
    (fun t ht => ((integrable_comp_smul_iff volume g (inv_ne_zero ht.ne')).2 hi).const_mul ((n:ℝ)*t^((n:ℝ)-4)))
    (by linarith) (by
      intro t ht
      have e := test n g (fun _ => 1) ht
      simp only [mul_one] at e
      rw [e];ring)
  have hi' : Integrable (fun tx => f n g tx*h tx) law := by
    refine h1.1.mono (by apply Measurable.aestronglyMeasurable;unfold f;fun_prop) ?_
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bh _)
  refine ⟨hi',?_⟩
  rw [law,integral_prod _ hi']
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => test n g (fun y => h (t,y)) ht.1)

end UV.ForwardDensity
