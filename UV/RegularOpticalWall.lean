import UV.RegularOpticalComparison

noncomputable section
open Real Set
namespace UV.OpticalCollar
variable {b k l L : ℝ} {P Q D h v : ℝ → ℝ}


theorem upper_exp (a c : ℝ) (hp : ∀ r∈Ioo 0 b, 0<P r)
    (hd : ∀ r∈Ioo 0 b, HasDerivAt P (D r) r)
    (hs : ∀ r∈Ioo 0 b,D r*a+P r*a^2 ≤ Q r*k^2) :
    dominates P Q b k (fun r => exp (a*r+c)) (fun r => P r*(a*exp (a*r+c))) := by
  refine ⟨by fun_prop,fun r hr => ⟨?_,_,exp_flux a c (hd r hr),?_⟩⟩
  · rw [inv_mul_cancel_left₀ (hp r hr).ne']
    exact exp_slope a c r
  · exact mul_le_mul_of_nonneg_right (hs r hr) (exp_pos _).le

theorem lower_exp (a : ℝ) (ha : a<0) (hb : 0<b) (hp : ∀ r∈Ioo 0 b, 0<P r)
    (hq : ∀ r∈Ioo 0 b, 0<Q r)
    (hd : ∀ r∈Ioo 0 b, HasDerivAt P (D r) r)
    (hs : ∀ r∈Ioo 0 b,Q r*k^2 ≤ D r*a+P r*a^2) :
    dominates P Q b k (fun r => -((exp (a*r)-exp (a*b))/(1-exp (a*b))))
      (fun r => -(P r*(a*exp (a*r))/(1-exp (a*b)))) := by
  have pos := sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hb))
  unfold dominates
  refine ⟨by fun_prop,fun r hr => ⟨?_,?_,?_,?_⟩⟩
  · rw [mul_neg,←mul_div_assoc,inv_mul_cancel_left₀ (hp r hr).ne']
    simpa only [add_zero] using ((((exp_slope a 0 r).sub_const (exp (a*b))).div_const
      (1-exp (a*b))).neg)
  · exact -((D r*a+P r*a^2)*exp (a*r)/(1-exp (a*b)))
  · simpa only [add_zero] using (((exp_flux a 0 (hd r hr)).div_const (1-exp (a*b))).neg)
  · rw [mul_neg,neg_le_neg_iff,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ pos.le
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le)
      (mul_nonneg (hq r hr).le (sq_nonneg k))).trans
        (mul_le_mul_of_nonneg_right (hs r hr) (exp_pos _).le)

theorem add {u f w : ℝ → ℝ} (hu : dominates P Q b k u v) (hf : dominates P Q b k f w) :
    dominates P Q b k (fun x => u x + f x) (fun x => v x + w x) := by
  refine ⟨hu.1.add hf.1,fun x hx => ⟨?_,?_⟩⟩
  · rw [mul_add]
    exact (hu.2 x hx).1.add (hf.2 x hx).1
  obtain ⟨a,ha,he⟩ := (hu.2 x hx).2
  obtain ⟨z,hz,hh⟩ := (hf.2 x hx).2
  exact ⟨_,ha.add hz,by rw [mul_add]; exact add_le_add he hh⟩

end UV.OpticalCollar
