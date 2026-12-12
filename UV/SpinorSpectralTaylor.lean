import UV.SpinorSpectralSlope

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real
open scoped Topology ContDiff RealInnerProductSpace

variable {f : ℝ → ℝ}

theorem intermediate (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x d : ℝ} (hx : 0<x) (hd : 0<x+d) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      2*(f (x+d)-f x-deriv f x*d) = deriv (deriv f) (x+t*d)*d^2 := by
  let F (t : ℝ) := f (x+t*d)+(1-t)*d*deriv f (x+t*d)
  let P (t : ℝ) := (1-t)*deriv (deriv f) (x+t*d)*d^2
  obtain ⟨h₁,hp⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hf
  obtain ⟨h₂,_⟩ := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hp
  have H (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (P t) t := by
    have h : 0 < x+t*d := by
      rcases le_total 0 d with h|h
      · exact add_pos_of_pos_of_nonneg hx (mul_nonneg ht.1 h)
      nlinarith [ht.2]
    have i := hasDerivAt_id' t
    have m := (i.mul_const d).const_add x
    have p := (h₁.differentiableAt (isOpen_Ioi.mem_nhds h)).hasDerivAt.comp
      (h:=fun s => x+s*d) t m
    have q := (h₂.differentiableAt (isOpen_Ioi.mem_nhds h)).hasDerivAt.comp
      (h:=fun s => x+s*d) t m
    convert p.add ((((i.const_sub 1).mul_const d)).mul q) using 1
    simp only [Function.comp_apply,P]
    ring
  have G (t : ℝ) (_ : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun r : ℝ => (1-r)^2) (-2*(1-t)) t := by
    convert (((hasDerivAt_id' t).const_sub 1).pow 2) using 1
    norm_num
  obtain ⟨t,ht,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F P zero_lt_one
    (fun t ht => (H t ht).continuousAt.continuousWithinAt)
    (fun t ht => H t (Ioo_subset_Icc_self ht)) _ _ (by fun_prop) G
  refine ⟨t,ht,?_⟩
  simp only [F,P,one_mul,zero_mul,sub_self,add_zero,zero_pow (by decide : 2 ≠ 0),
    one_pow,sub_zero] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht.2.ne' : 1-t ≠ 0)
  linarith

variable {ι : Type*} {l : Filter ι} {r d : ι → ℝ}

theorem small_ratio (hr : Tendsto r l atTop) {C : ℝ}
    (hd : ∀ᶠ i in l, |d i| ≤ C*r i) :
    Tendsto (fun i => d i/(r i)^2) l (𝓝 0) := by
  have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ (fun i => d i/r i)) := by
    refine ⟨C,?_⟩
    change ∀ᶠ i in l, ‖d i/r i‖ ≤ C
    filter_upwards [hd,hr.eventually (eventually_gt_atTop (0:ℝ))] with i h hi
    simpa [Real.norm_eq_abs,abs_div,abs_of_pos hi,div_le_iff₀ hi] using h
  exact (isBoundedUnder_le_mul_tendsto_zero hb (tendsto_inv_atTop_zero.comp hr)).congr'
    (.of_forall fun i => by simp only [Function.comp_apply]; ring)

theorem offset_limit (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (hs : Tendsto (fun x => x^2*deriv (deriv f) x) atTop (𝓝 (-1))) (hr : Tendsto r l atTop)
    {C : ℝ} (hd : ∀ᶠ i in l, |d i| ≤ C*r i) :
    Tendsto (fun i => r i^2 * (2*(f (r i^2+d i)-f (r i^2)-deriv f (r i^2)*d i)) +
      (d i/r i)^2) l (𝓝 0) := by
  let p (i : ι) (t : ℝ) := t ∈ Ioo (0:ℝ) 1 ∧
    2*(f (r i^2+d i)-f (r i^2)-deriv f (r i^2)*d i) =
      deriv (deriv f) (r i^2+t*d i)*d i^2
  let t (i : ι) := Classical.epsilon (p i)
  have hi := hr.eventually (eventually_gt_atTop (0:ℝ))
  have hp : ∀ᶠ i in l, p i (t i) := by
    filter_upwards [hi,hd,hr.eventually (eventually_gt_atTop C)] with i h g hC
    exact Classical.epsilon_spec (show ∃ a, p i a from
      intermediate hf (pow_pos h 2) (by nlinarith [neg_le_abs (d i)]))
  let y (i : ι) := r i^2+t i*d i
  have hy : Tendsto (fun i => y i/r i^2) l (𝓝 1) := by
    have b : ∀ᶠ i in l, |t i*d i| ≤ C*r i := by
      filter_upwards [hp,hd] with i ht h
      rw [abs_mul,abs_of_pos ht.1.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.1.2.le).trans h
    have g := (small_ratio hr b).const_add 1
    rw [add_zero] at g
    apply g.congr'
    filter_upwards [hi] with i h
    unfold y
    field_simp
  have yt : Tendsto y l atTop := by
    have h := hy.pos_mul_atTop zero_lt_one ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr)
    apply h.congr'
    filter_upwards [hi] with i a
    exact div_mul_cancel₀ _ (by positivity : r i^2 ≠ 0)
  have u := ((hs.comp yt).div (hy.pow 2) (by norm_num)).add_const 1
  norm_num at u
  have hb : IsBoundedUnder (· ≤ ·) l (norm ∘ (fun i => (d i/r i)^2)) := by
    refine ⟨C^2,?_⟩
    change ∀ᶠ i in l, ‖(d i/r i)^2‖ ≤ C^2
    filter_upwards [hd,hi] with i h a
    simp only [Real.norm_eq_abs,abs_pow,abs_div,abs_of_pos a]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ a).mpr h) 2
  apply (u.zero_mul_isBoundedUnder_le hb).congr'
  filter_upwards [hp,hi,yt.eventually (eventually_gt_atTop (0:ℝ))] with i h a b
  rw [h.2]
  change (y i^2*deriv (deriv f) (y i)/(y i/r i^2)^2+1)*(d i/r i)^2 =
    r i^2*(deriv (deriv f) (y i)*d i^2)+(d i/r i)^2
  field_simp

end UV.SpinorSpectral
