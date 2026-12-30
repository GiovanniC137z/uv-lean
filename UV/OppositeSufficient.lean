import UV.OppositeDominant

/-! Sufficiency at arbitrary unequal powers for one charged and one neutral duration. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

theorem positive_pair (ha : 0<α) (hb : 0<β) : ∀ i, 0<(![α,β] : Fin 2 → ℝ) i := by
  intro i
  fin_cases i
  · exact ha
  exact hb

def score (P α β : ℝ) (w : Fin 2 → ℝ) := price P (w 0) (w 1)*power ![α,β] w

theorem integral_dominant (ha : 0<α) (hb : 0<β) (hd : 0<d)
    (h : Conditions P α β) :
    (∫⁻ w in box 1 d,score P α β w)<⊤ := by
  obtain ⟨l,k,hl,hl',hk,hk',h₁,h₂⟩ := margins ha h
  let γ : Fin 2 → ℝ := ![α-l,β]
  let b : ℝ := 1/2+2*k
  have hγ : ∀ i,0<γ i := positive_pair (sub_pos.mpr hl') hb
  have hg : b < ∑ i,γ i := by rw [Fin.sum_univ_two]; exact h₁
  have hf := DurationCorner.model_sufficient hγ hd (by unfold b;positivity) hg
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (moment_fin h₂) hf)
  rw [←lintegral_const_mul _ (DurationCorner.model_meas _ _)]
  apply setLIntegral_mono' (box_meas _ _)
  intro w hw
  have hu := (mem_box.mp hw 0).1
  have hv := (mem_box.mp hw 1).1
  apply le_trans (mul_le_mul' (price_dominant P hk hk' hl hu hv) le_rfl)
  rw [mul_comm _ (moment _),mul_assoc,model_product _ _ _ _ _ hu hv]

theorem score_meas (P α β : ℝ) : Measurable (score P α β) := by
  let f (w : Fin 2 → ℝ) (x : ℝ) :=
    (Ioc (root (w 0)) (1/4)).indicator (rad P (w 0+w 1)) x
  have hm : Measurable (Function.uncurry f) := by
    change Measurable ({z : (Fin 2 → ℝ)×ℝ | root (z.1 0)<z.2 ∧ z.2≤1/4}.indicator
      (fun z => rad P (z.1 0+z.1 1) z.2))
    refine Measurable.indicator ?_ (MeasurableSet.inter ?_ ?_)
    · unfold rad ret
      fun_prop
    · unfold root
      exact measurableSet_lt (by fun_prop) measurable_snd
    exact measurableSet_le measurable_snd measurable_const
  have he (w : Fin 2 → ℝ) : ann P (w 0+w 1) (root (w 0)) = ∫⁻ x,f w x :=
    (lintegral_indicator measurableSet_Ioc _).symm
  unfold score price MixedReturn.model
  simp_rw [he]
  exact (Measurable.mul (by fun_prop) hm.lintegral_prod_right).mul (power_meas _)

end UV.OppositeShifts
