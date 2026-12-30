import UV.OpticalWeak
open MeasureTheory

noncomputable section
open Real Set
namespace UV.OpticalCollar
variable {b k l L : ℝ} {P Q D h v : ℝ → ℝ}


/-- The continuation after b enters only via the right boundary inequalities. -/
theorem optical_flux {m M : ℝ} (hm : 0<m) (hM : 0<M) (hb : 0<b) (hk : 0<k) (hl : 0<l) (hL : l<L)
    (hp : ∀ r∈Ioo 0 b, 0<P r) (hB : ∀ r∈Ioo 0 b,m≤Q r ∧ Q r≤M) (hn : ∀ r∈Ioo 0 b,0≤h r)
    (hd : ∀ r∈Ioo 0 b, HasDerivAt P (D r) r)
    (hh : ContinuousOn h (Icc 0 b))
    (dh : ∀ r∈Ioo 0 b, HasDerivAt h ((P r)⁻¹*v r) r)
    (iv : ∀ x y : ℝ,0<x → x<y → y<b →
      IntervalIntegrable (fun r => Q r*k^2*h r) volume x y ∧ v y-v x = ∫ r in x..y,Q r*k^2*h r)
    (left : h 0=1) (right : h b ∈ Icc (0:ℝ) 1)
    (lower : ∀ r∈Ioo 0 b,M-P r*L^2+L*D r/k<0)
    (upper : ∀ r∈Ioo 0 b,0<m-P r*l^2+l*D r/k ∧ 0<m-P r*l^2-l*D r/k) :
    ∀ r∈Icc 0 b, (exp (-L*k*r)-exp (-L*k*b))/(1-exp (-L*k*b)) ≤ h r ∧
      h r ≤ exp (-l*k*r)+exp (-l*k*(b-r)) := by
  have fl := flux_bounds hB hh hn iv
  have neg (r) (hr : r∈Ioo 0 b) : HasDerivAt (fun x => -h x) ((P r)⁻¹*(-v r)) r := by
    rw [mul_neg];exact (dh r hr).neg
  have ha : -L*k<0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hl.trans hL)) hk
  have hs := lower_exp _ ha hb hp (Q:=fun _ => M) (fun _ _ => hM) hd (k:=k) (fun r hr => by
    have H := lower r hr
    field_simp at H
    rw [mul_zero] at H
    linarith [mul_neg_of_pos_of_neg hk H])
  have u := upper_exp (-l*k) 0 hp hd (k:=k) (Q:=fun _ => m) (fun r hr => by
    have H := (upper r hr).1
    field_simp at H
    rw [zero_mul] at H
    linarith [mul_pos hk H])
  have w := upper_exp (l*k) (-l*k*b) hp hd (k:=k) (Q:=fun _ => m) (fun r hr => by
    have H := (upper r hr).2
    field_simp at H
    rw [zero_mul] at H
    linarith [mul_pos hk H])
  intro r hr
  constructor
  · have H := integrated_compare hp hM hk hh dh (fun x y a b c => (fl x y a b c).1) hs
      (by
        have hn' := (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hb))).ne'
        rw [mul_zero,exp_zero,left,div_self hn']
        norm_num)
      (by simpa using right.1) r hr
    linarith
  · have H := integrated_compare hp hm hk (v:=fun x => -v x) hh.neg neg
      (fun x y a b c => (fl x y a b c).2) (add u w)
      (by simp [left,(exp_pos _).le])
      (by
        have he : l*k*b+ -l*k*b=0 := by ring
        simp only [he,add_zero,exp_zero]
        linarith [right.2,exp_pos (-l*k*b)])
      r hr
    simp only [add_zero,show l*k*r+ -l*k*b= -l*k*(b-r) by ring] at H
    linarith

end UV.OpticalCollar
