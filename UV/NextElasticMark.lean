import UV.NextElasticRecoil
import UV.DiracCrossedMark
import UV.ContinueNormalLegProfile

/-! Endpoint control of the genuine 248-ball light mark. -/
noncomputable section
namespace UV.Elastic
open Real MeasureTheory Set DiracTransfer

def weight (L m t : ℝ) := lightMark L m (2*m^2*t)^2

theorem weight_continuous (L m : ℝ) : Continuous (weight L m) := by
  have h : Continuous fun y : ℝ => EuclideanSpace.single (0:Fin 248) y := by
    have e : (fun y : ℝ => EuclideanSpace.single (0:Fin 248) y) =
        fun y : ℝ => y • EuclideanSpace.single (0:Fin 248) (1:ℝ) := by
      ext y i
      simp [EuclideanSpace.single_apply]
    rw [e];fun_prop
  have hm : Continuous ballMark := Complex.continuous_re.comp (normal_shell_characteristic_continuous.comp h)
  unfold weight lightMark
  fun_prop

theorem weight_le (L m t : ℝ) : weight L m t ≤ 1 := by
  unfold weight lightMark ballMark
  rw [←sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  exact (Complex.abs_re_le_norm _).trans (normal_shell_characteristic_le_one _)

theorem weight_tail {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    ∃ C : ℝ, 0<C ∧ ∀ t : ℝ, 0<t → weight L m t ≤ C/t^4 := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_decay (Fin 248) (by simp)
  refine ⟨C^2/(L*m)^4,by positivity,fun t ht => ?_⟩
  let X := 2*m^2*t
  let x := L*√(X*(1+X/(4*m^2)))
  have pos : 0<X := by unfold X;positivity
  have eq : X*(1+X/(4*m^2)) = (m*width t)^2 := by
    rw [mul_pow,width_sq ht]; unfold X;field_simp;ring
  have le : L*m*t ≤ x := by
    unfold x
    have hw := width_gt ht
    have wp := ht.trans hw
    rw [eq,sqrt_sq (by positivity),←mul_assoc]
    gcongr
  have xp : 0<x := lt_of_lt_of_le (by positivity) le
  have b := h (EuclideanSpace.single (0:Fin 248) x)
  rw [EuclideanSpace.norm_single,Real.norm_of_nonneg xp.le] at b
  have bound : |ballMark x| ≤ C/(L*m*t)^2 := (Complex.abs_re_le_norm _).trans
    (b.trans (div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)))
  change ballMark x ^ 2 ≤ _
  rw [←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) bound 2).trans_eq ?_
  rw [div_pow,←pow_mul]
  ring

def Controlled (f : ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ t : ℝ, 0<t → t≤1 → |f t| ≤ C / √t) ∧
  (∀ t : ℝ, 1<t → |f t| ≤ C*t)

theorem integrable_profile {L m C : ℝ} (hl : 0<L) (hm : 0<m)
    {f : ℝ→ℝ} (mf : Measurable f) (hf : Controlled f C) :
    IntegrableOn (fun t => weight L m t * f t) (Ioi 0) := by
  have mW := (weight_continuous L m).measurable
  have i : IntegrableOn (fun t => weight L m t*f t) (Ioc 0 1) := by
    have hi : IntegrableOn (fun t : ℝ => t^(-(1/2:ℝ))) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      norm_num
    apply (hi.const_mul C).mono' (mW.mul mf).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change 0<t ∧ t≤1 at ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤weight L m t from sq_nonneg _),
      Real.rpow_neg ht.1.le,←Real.sqrt_eq_rpow,←div_eq_mul_inv]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le _ _ _)).trans (hf.1 t ht.1 ht.2)
  have j : IntegrableOn (fun t => weight L m t*f t) (Ioi 1) := by
    obtain ⟨K,hK,b⟩ := weight_tail hl hm
    apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) zero_lt_one).const_mul
      (K*C)).mono' (mW.mul mf).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0<t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤weight L m t from sq_nonneg _),
      Real.rpow_neg hp.le]
    apply (mul_le_mul (b t hp) (hf.2 t ht) (abs_nonneg _) (by positivity)).trans_eq
    norm_num
    field_simp
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact i.union j


theorem radial_bound {f : ℝ→ℝ}
    (h : ∀ t : ℝ, 0<t → |f t| ≤ 1+|1-t| *width t/t) : Controlled f 5 := by
  constructor
  · intro t ht hu
    have a : width t ≤ 2*√t := by
      apply (sq_le_sq₀ (ht.trans (width_gt ht)).le (by positivity)).mp
      rw [width_sq ht,mul_pow,sq_sqrt ht.le]
      nlinarith
    have b : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have x := mul_le_mul b a (ht.trans (width_gt ht)).le zero_le_one
    have v : √t ≤ 1 := by nlinarith [sq_sqrt ht.le]
    apply (h t ht).trans
    have e : 1+|1-t| *width t/t ≤ 1+2*√t/t := by
      apply add_le_add le_rfl; apply div_le_div_of_nonneg_right _ ht.le; linarith only [x]
    apply e.trans
    rw [show 2*√t/t=2/√t by field_simp;rw [sq_sqrt ht.le]]
    field_simp
    linarith
  · intro t hu
    have ht : 0<t := by linarith
    have a : width t ≤ 2*t := by
      apply (sq_le_sq₀ (ht.trans (width_gt ht)).le (by positivity)).mp
      rw [width_sq ht];nlinarith
    have b : |1-t| ≤ t := abs_le.mpr ⟨by linarith,by linarith⟩
    apply (h t ht).trans
    have x := mul_le_mul b a (ht.trans (width_gt ht)).le ht.le
    field_simp
    nlinarith

theorem weight_integrable {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    IntegrableOn (weight L m) (Ioi 0) := by
  have h : Controlled (fun _ => 1) 5 := radial_bound fun t ht => by
    rw [abs_one]
    have hw := ht.trans (width_gt ht)
    exact le_add_of_nonneg_right (by positivity)
  simpa using integrable_profile hl hm measurable_const h

theorem correction_integrable {L m : ℝ} (hl : 0<L) (hm : 0<m) :
    IntegrableOn (fun t => weight L m t * correction t) (Ioi 0) := by
  refine integrable_profile hl hm (by unfold correction width; fun_prop) (radial_bound ?_)
  intro t ht
  unfold correction
  refine (abs_add_le _ _).trans ?_
  rw [abs_one,abs_div,abs_mul,abs_of_pos ht,abs_of_pos (sub_pos.mpr (width_gt ht)),
    abs_sub_comm t 1]
  gcongr
  linarith

end UV.Elastic
