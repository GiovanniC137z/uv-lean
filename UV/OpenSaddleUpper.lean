import UV.OpenExponential

/-! A global exponential envelope, including radial regions away from the tip without assuming boundedness of their density. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



variable {w : ℝ → ℝ} {δ : ℝ}

theorem Tip.margin (hw : Tip p A w) (hp : 0<p) (hA : 0<A) (hd : 0<δ) (hd' : δ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ r ∈ unitBand, w r ≤ (1+C*w r)*exp (-((1-δ)*A*r^(-p))) := by
  obtain ⟨t,ht,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hw.bounds hA hd)
  let B := (1-δ)*A*t^(-p)
  refine ⟨exp B,exp_pos _,fun r hr => ?_⟩
  rcases le_total r t with hrt | hrt
  · exact (hb (show r ∈ Ioc 0 t from ⟨hr.1,hrt⟩)).2.trans
      (le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right
        (mul_nonneg (exp_pos _).le (hw.nonneg _))))
  have H : (1-δ)*A*r^(-p) ≤ B :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht hrt (neg_nonpos.mpr hp.le))
      (mul_nonneg (sub_nonneg.mpr hd'.le) hA.le)
  calc
    _ = exp B * w r * exp (-B) := by rw [exp_neg,mul_comm (exp B),mul_assoc,
          mul_inv_cancel₀ (exp_pos _).ne',mul_one]
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (exp_le_exp.mpr (neg_le_neg H)) (exp_pos _).le
      (add_nonneg zero_le_one (mul_nonneg (exp_pos _).le (hw.nonneg r)))

theorem Tip.upper (hw : Tip p A w) (hm : 0<m) (ha : 0<α) (hp : 0<p) (hA : 0<A)
    (hd : 0<δ) (hd' : δ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ z : ℝ, 0<z →
      vector α m w z ≤ C * exp (-(scale α p z*((1-δ)*cost α p A))) := by
  obtain ⟨B,hB,hb⟩ := hw.margin hp hA hd hd'
  refine ⟨(1+B)/m^2,by positivity,fun z hz => ?_⟩
  let E := exp (-(scale α p z*((1-δ)*cost α p A)))
  have hint : IntegrableOn (fun r => (1+B*w r)*E/m^2) unitBand :=
    (((integrableOn_const (by simp [unitBand])).add (hw.integrable.const_mul B)).mul_const E).div_const _
  calc
    _ ≤ ∫ r in unitBand, (1+B*w r)*E/m^2 := by
      apply setIntegral_mono_on (hw.integral α hm hz.le) hint measurableSet_Ioc
      intro r hr
      have hnn := hw.nonneg r
      have hlin : -((1-δ)*A*r^(-p)) + -(z*r^α) ≤ -(scale α p z*((1-δ)*cost α p A)) := by
        have H := mul_le_mul_of_nonneg_left (saddle ha hp hA hr.1 hz) (sub_nonneg.mpr hd'.le)
        linarith only [H,show 0≤δ*(z*r^α) by have := hr.1; positivity]
      have hheat : 0 < heat α z r := exp_pos _
      rw [marked,←mul_div_assoc]
      apply div_le_div₀ (mul_nonneg (by positivity) (exp_pos _).le) _ (by positivity)
        (denom_lower α m r hz.le)
      refine (mul_le_mul_of_nonneg_right (hb r hr) hheat.le).trans ?_
      rw [heat,mul_assoc,←exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hlin) (by positivity)
    _ = _ := by
      rw [integral_div,integral_mul_const,integral_add (integrable_const (1:ℝ))
        ((show Integrable w (volume.restrict unitBand) from hw.integrable).const_mul B),integral_const_mul,hw.prob,setIntegral_const]
      simp [unitBand,E]
      ring

end UV.OpenRadial
