import UV.RegularOpticalWall

noncomputable section
open Real Set
namespace UV.OpticalCollar
variable {b k l L : ℝ} {P Q D h v : ℝ → ℝ}


/-- The continuation after b enters only via the right boundary inequalities. -/
theorem optical (hb : 0<b) (hk : 0<k) (hl : 0<l) (hL : l<L)
    (hp : ∀ r∈Ioo 0 b, 0<P r) (hq : ∀ r∈Ioo 0 b, 0<Q r)
    (hd : ∀ r∈Ioo 0 b, HasDerivAt P (D r) r)
    (hh : ContinuousOn h (Icc 0 b))
    (dh : ∀ r∈Ioo 0 b, HasDerivAt h ((P r)⁻¹*v r) r)
    (dv : ∀ r∈Ioo 0 b, HasDerivAt v (Q r*k^2*h r) r)
    (left : h 0=1) (right : h b ∈ Icc (0:ℝ) 1)
    (lower : ∀ r∈Ioo 0 b,Q r-P r*L^2+L*D r/k<0)
    (upper : ∀ r∈Ioo 0 b,0<Q r-P r*l^2+l*D r/k ∧ 0<Q r-P r*l^2-l*D r/k) :
    ∀ r∈Icc 0 b, (exp (-L*k*r)-exp (-L*k*b))/(1-exp (-L*k*b)) ≤ h r ∧
      h r ≤ exp (-l*k*r)+exp (-l*k*(b-r)) := by
  have hd₁ : dominates P Q b k h v :=
    ⟨hh,fun r hr => ⟨dh r hr,_,dv r hr,le_rfl⟩⟩
  have hd₂ : dominates P Q b k (fun x => -h x) (fun x => -v x) := by
    refine ⟨hh.neg,fun r hr => ⟨?_,_,(dv r hr).neg,?_⟩⟩
    · rw [mul_neg]; exact (dh r hr).neg
    · rw [mul_neg]
  have ha : -L*k<0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hl.trans hL)) hk
  have hs := lower_exp _ ha hb hp hq hd (k:=k) (fun r hr => by
    have H := lower r hr
    field_simp at H
    rw [mul_zero] at H
    linarith [mul_neg_of_pos_of_neg hk H])
  have u := upper_exp (-l*k) 0 hp hd (k:=k) (Q:=Q) (fun r hr => by
    have H := (upper r hr).1
    field_simp at H
    rw [zero_mul] at H
    linarith [mul_pos hk H])
  have w := upper_exp (l*k) (-l*k*b) hp hd (k:=k) (Q:=Q) (fun r hr => by
    have H := (upper r hr).2
    field_simp at H
    rw [zero_mul] at H
    linarith [mul_pos hk H])
  intro r hr
  constructor
  · refine compare hb hp hq hk hd₁ hs ?_ ?_ r hr
    · have hn := (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hb))).ne'
      rw [mul_zero,exp_zero,left,div_self hn]
    · simpa using right.1
  · have H := compare hb hp hq hk (add u w) hd₂ (by simp [left,(exp_pos _).le])
      (by
        have he : l*k*b+ -l*k*b=0 := by ring
        simp only [he,add_zero,exp_zero]
        exact right.2.trans (le_add_of_nonneg_left (exp_pos _).le)) r hr
    rwa [add_zero,show l*k*r+ -l*k*b= -l*k*(b-r) by ring] at H

end UV.OpticalCollar
