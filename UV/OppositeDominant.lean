import UV.OppositeInterpolation

/-! Integrate out the radial power, retaining a strictly subcritical two-duration model. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.OppositeShifts

open UV.ExpandedNormalWord UV.MixedReturn
open UV.DurationCorner (box mem_box box_meas power power_meas Above Below)
open UV.AngularWord (allCharged contribution cube)
variable {P α β u v r d l k t p q : ℝ}

def moment (s : ℝ) := directionalEndpointMass (s+1) 1

theorem moment_fin {s : ℝ} (hs : -1<s) : moment s<⊤ := by
  rw [moment,directionalEndpointMass_eq zero_lt_one,if_pos (by linarith)]
  exact ENNReal.ofReal_lt_top

theorem price_dominant (P : ℝ) (hk : 0<k) (hk1 : k<1) (hl : 0<l)
    (hu : 0<u) (hv : 0<v) :
    price P u v ≤ ENNReal.ofReal ((u+v)^(-(1/2+2*k))*u^(-l))*moment (8*l+4*k-P) := by
  have ht := add_pos hu hv
  let s := 8*l+4*k-P
  have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r^s)) := by fun_prop
  have hs : Ioc (root u) (1/4) ⊆ Ioo (0:ℝ) 1 := fun r h =>
    ⟨(root_pos hu).trans h.1,h.2.trans_lt (by norm_num)⟩
  rw [price,model,ann,←lintegral_const_mul _ (rad_meas _ _),moment,
    directionalEndpointMass,add_sub_cancel_right,←lintegral_const_mul _ hm]
  apply le_trans _ (lintegral_mono_set hs)
  apply setLIntegral_mono' measurableSet_Ioc
  intro r hr
  rw [rad,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (distribute P hk hk1 hl hu ht hr.1)

theorem power_pair (α β : ℝ) (w : Fin 2 → ℝ) :
    power ![α,β] w = ENNReal.ofReal ((w 0)^(α-1))*ENNReal.ofReal ((w 1)^(β-1)) := by
  simp only [power,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

theorem model_product (α β l b : ℝ) (w : Fin 2 → ℝ) (hu : 0<w 0) (hv : 0<w 1) :
    ENNReal.ofReal ((w 0+w 1)^(-b)*(w 0)^(-l))*power ![α,β] w =
      DurationCorner.model ![α-l,β] b w := by
  rw [DurationCorner.model,power_pair,power_pair,Fin.sum_univ_two,
    ENNReal.ofReal_mul (by positivity),mul_assoc,←mul_assoc (ENNReal.ofReal ((w 0)^(-l))),
    ←ENNReal.ofReal_mul (by positivity),←rpow_add hu,show -l+(α-1)=α-l-1 by ring]

end UV.OppositeShifts
