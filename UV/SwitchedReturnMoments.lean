import UV.ClosedReturnLiftedHeat

/-! Heat and dwell-time factors in the short, contractible switched return. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.SectorPlane

/-- After integrating the larger radius and the two reverse heat lifts, each
transverse moment has this integrable majorant on the short-time wedge. -/
theorem switched_wedge_integrable (n : ℕ) :
    IntegrableOn (fun x : ℝ×ℝ => x.1^(-(3/2):ℝ) *
      ((x.2/x.1^3)^n+(x.2/x.1^2)^n))
      {x | x.1∈Ioo (0:ℝ) 1 ∧ x.2∈Ioo (0:ℝ) (x.1^5)} (volume.prod volume) := by
  let F := fun x : ℝ×ℝ => x.1^(-(3/2):ℝ)*((x.2/x.1^3)^n+(x.2/x.1^2)^n)
  let W := {x : ℝ×ℝ | x.1∈Ioo (0:ℝ) 1 ∧ x.2∈Ioo (0:ℝ) (x.1^5)}
  have mw : MeasurableSet W := (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (measurable_fst.pow_const 5)))
  rw [← integrable_indicator_iff mw]
  let G := W.indicator (fun x : ℝ×ℝ => 2/x.1^2)
  have mG : Measurable G := (by fun_prop : Measurable (fun x : ℝ×ℝ => 2/x.1^2)).indicator mw
  have sectionEq (d : ℝ) : (fun t => G (d,t)) = (Ioo 0 (d^5)).indicator
      (fun _ : ℝ => if d∈Ioo (0:ℝ) 1 then 2/d^2 else 0) := by
    funext t
    have iffW : (d,t)∈W ↔ d∈Ioo (0:ℝ) 1 ∧ t∈Ioo (0:ℝ) (d^5) := Iff.rfl
    by_cases a : d∈Ioo (0:ℝ) 1 <;> by_cases b : t∈Ioo (0:ℝ) (d^5) <;> simp only [G,indicator_apply,iffW,a,b,if_true,if_false,and_self,true_and,false_and,ite_self]
  have ig : Integrable G (volume.prod volume) := by
    apply (integrable_prod_iff mG.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all; intro d
      rw [sectionEq,integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (hs:=measure_Ioo_lt_top.ne)
    · have normEq (d : ℝ) : (∫ t, ‖G (d,t)‖) =
          (Ioo (0:ℝ) 1).indicator (fun s => 2*s^3) d := by
        simp_rw [show ∀ t, G (d,t) = _ from congrFun (sectionEq d), norm_indicator_eq_indicator_norm]
        rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul]
        by_cases h : d∈Ioo (0:ℝ) 1
        · rw [if_pos h,indicator_of_mem h,Real.norm_of_nonneg (by positivity)]
          simp only [measureReal_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (pow_nonneg h.1.le _)]
          field_simp [h.1.ne']
        · simp [h]
      simp_rw [normEq]
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact ((continuous_const.mul (continuous_id.pow 3)).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  apply ig.mono' ((by dsimp [F]; fun_prop : Measurable F).indicator mw).aestronglyMeasurable
  apply ae_of_all; intro x
  by_cases h : x∈W
  · obtain ⟨⟨hd,cap⟩,ht,short⟩ := (show x.1∈Ioo (0:ℝ) 1 ∧ x.2∈Ioo (0:ℝ) (x.1^5) from h)
    change ‖W.indicator F x‖ ≤ G x
    rw [indicator_of_mem h,show G x=2/x.1^2 from indicator_of_mem h _]
    have rle (k : ℕ) (hk : k≤5) : x.2/x.1^k ≤ 1 := by
      rw [div_le_one (pow_pos hd k)]
      exact short.le.trans (pow_le_pow_of_le_one hd.le cap.le hk)
    have pw (k : ℕ) (hk : k≤5) : (x.2/x.1^k)^n≤1 := pow_le_one₀ (by positivity) (rle k hk)
    have dep : x.1^(-(3/2):ℝ) ≤ (x.1^2)⁻¹ := by
      rw [←Real.rpow_natCast x.1 2,←Real.rpow_neg hd.le]
      exact Real.rpow_le_rpow_of_exponent_ge hd cap.le (by norm_num)
    dsimp [F]
    rw [abs_of_nonneg (by positivity),div_eq_mul_inv (2:ℝ)]
    have bd := mul_le_mul dep (show (x.2/x.1^3)^n+(x.2/x.1^2)^n≤2 by linarith [pw 3 (by decide),pw 2 (by decide)])
      (by positivity) (by positivity)
    linarith only [bd]
  · simp [G,h]

end UV.ClosedReturn
