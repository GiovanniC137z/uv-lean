import UV.NextInclusiveEnergy

/-! The radial S³ Green average in polar coordinates about the chosen direction.
The normalized angular element (2/π) sin² θ dθ, in x = cot θ, has density
(2/π)/(1+x²)². Neither pole is in the chart. -/
noncomputable section
namespace UV.Inclusive.Sphere
open MeasureTheory Real Set Filter
open scoped Topology

def product (c x : ℝ) := (1+x^2)⁻¹ * (1+(c*x)^2)⁻¹

theorem product_bound (c x : ℝ) : ‖product c x‖ ≤ (1+x^2)⁻¹ := by
  unfold product
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (sq_nonneg _)))

theorem product_integrable (c : ℝ) : Integrable (product c) :=
  integrable_inv_one_add_sq.mono' (by unfold product; fun_prop)
    (.of_forall (product_bound c))

theorem product_value_aux {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≠ 1) :
    (∫ x, product c x) = π/(1+c) := by
  rcases hc.eq_or_lt with he | hp
  · subst c
    simp [product,integral_univ_inv_one_add_sq]
  let g := fun x : ℝ => (1+x^2)⁻¹
  have eq (x : ℝ) : (1-c^2) * product c x = g x - c^2 * g (c*x) := by
    have h : 0 < 1 + x^2 := by positivity
    have k : 0 < 1 + (c*x)^2 := by positivity
    unfold product g
    field_simp
    ring
  apply mul_left_cancel₀ (show (1:ℝ)-c^2 ≠ 0 by
    rw [show 1-c^2=(1-c)*(1+c) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by positivity))
  rw [←integral_const_mul]
  simp_rw [eq]
  have ig : Integrable g := integrable_inv_one_add_sq
  have ig' := (integrable_comp_mul_left_iff g hp.ne').mpr ig
  rw [integral_sub ig (ig'.const_mul _),integral_const_mul,Measure.integral_comp_mul_left g,
    abs_of_pos (inv_pos.mpr hp),smul_eq_mul,show (∫ x,g x) = π from integral_univ_inv_one_add_sq]
  field_simp
  ring

theorem product_value {c : ℝ} (hc : 0 ≤ c) : (∫ x, product c x) = π/(1+c) := by
  by_cases h : c = 1
  · subst c
    have ht : Tendsto (fun a => ∫ x, product a x) (𝓝[>] (1:ℝ)) (𝓝 (∫ x, product 1 x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => (1+x^2)⁻¹)
        (.of_forall fun _ => by unfold product; fun_prop)
        (.of_forall fun a => .of_forall (product_bound a)) integrable_inv_one_add_sq ?_
      refine .of_forall fun x => ContinuousAt.continuousWithinAt ?_
      unfold product
      fun_prop (disch := positivity)
    have ht' : Tendsto (fun a : ℝ => π/(1+a)) (𝓝[>] 1) (𝓝 (π/(1+1))) :=
      ContinuousAt.continuousWithinAt (by fun_prop (disch := norm_num))
    apply tendsto_nhds_unique ht
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 1 < a := ha
    exact (product_value_aux (by linarith) ha'.ne').symm
  exact product_value_aux hc h

def density (x : ℝ) := (2/π)*(1+x^2)⁻¹^2

theorem normalized : (∫ x,density x) = 1 := by
  have e (x : ℝ) : density x = 2/π * product 1 x := by simp [density,product,pow_two]
  simp_rw [e]
  rw [integral_const_mul,product_value zero_le_one]
  field_simp
  norm_num


def axial (A B x : ℝ) := A - B*x/√(1+x^2)

theorem axial_product {A B D : ℝ} (ha : 0 < A) (he : B^2 = A^2-D^2) (x : ℝ) :
    axial A B x * axial A B (-x) = A^2*(1+(D/A*x)^2)/(1+x^2) := by
  unfold axial
  rw [neg_sq,mul_neg,neg_div,sub_neg_eq_add,mul_comm,←sq_sub_sq,div_pow,mul_pow,
    Real.sq_sqrt (by positivity),he]
  field_simp
  ring

theorem axial_pos {A B D : ℝ} (ha : 0 < A) (he : B^2 = A^2-D^2) (x : ℝ) :
    0 < axial A B x := by
  have h : 0 < axial A B x * axial A B (-x) := by rw [axial_product ha he]; positivity
  have s : axial A B x + axial A B (-x) = 2*A := by
    unfold axial
    rw [neg_sq]
    ring
  rcases mul_pos_iff.mp h with h|h
  · exact h.1
  linarith [h.1,h.2]

def green (R r x : ℝ) :=
  density x * (R^2 / axial (R^2+r^2) (2*R*r) x)

theorem reflected {R r : ℝ} (hr : 0 < R) (x : ℝ) :
    green R r x + green R r (-x) =
      (4/π * (R^2/(R^2+r^2))) * product (|R^2-r^2|/(R^2+r^2)) x := by
  let A := R^2+r^2
  let B := 2*R*r
  let D := |R^2-r^2|
  have ha : 0 < A := by unfold A; positivity
  have he : B^2 = A^2-D^2 := by unfold A B D; rw [sq_abs]; ring
  change density x * (R^2 / axial A B x) + density (-x) * (R^2 / axial A B (-x)) =
    (4/π * (R^2/A)) * product (D/A) x
  have s : axial A B (-x) + axial A B x = 2*A := by
    unfold axial
    rw [neg_sq]
    ring
  rw [show density (-x) = density x by simp [density],←mul_add,div_add_div (R^2) (R^2)
    (axial_pos (B:=B) ha he x).ne' (axial_pos (B:=B) ha he (-x)).ne',mul_comm (axial A B x),
    ←mul_add,s,axial_product ha he]
  unfold density product
  field_simp
  ring

theorem sphere {R : ℝ} (hr : 0 < R) (r : ℝ) :
    Integrable (green R r) ∧ (∫ x, green R r x) = if r^2 ≤ R^2 then 1 else R^2/r^2 := by
  let A := R^2+r^2
  let D := |R^2-r^2|
  have ha : 0 < A := by unfold A; positivity
  have he : (2*R*r)^2 = A^2-D^2 := by unfold A D; rw [sq_abs]; ring
  have hn (x : ℝ) : 0 ≤ green R r x :=
    mul_nonneg (by unfold density; positivity)
      (div_nonneg (sq_nonneg _) (axial_pos ha he x).le)
  have hi : Integrable (green R r) := by
    apply ((product_integrable (D/A)).const_mul (4/π * (R^2/A))).mono'
    · unfold green density axial
      fun_prop
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (hn x)]
    exact (le_add_of_nonneg_right (hn (-x))).trans_eq (reflected hr x)
  refine ⟨hi,?_⟩
  have h := integral_add hi hi.comp_neg
  rw [integral_neg_eq_self] at h
  simp_rw [reflected hr] at h
  rw [integral_const_mul,product_value (by positivity)] at h
  rw [←two_mul] at h
  rw [←mul_left_cancel_iff_of_pos (show (0:ℝ)<2 by norm_num),←h]
  split
  · next hh =>
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    have hpos : 0 < 1+(R^2-r^2)/(R^2+r^2) := add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (sub_nonneg.mpr hh) ha.le)
    field_simp
    ring
  · next hh =>
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hh))]
    have hpos : 0 < 1+ -(R^2-r^2)/(R^2+r^2) := add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (lt_of_not_ge hh).le)) ha.le)
    have hrr : 0 < r^2 := (sq_nonneg R).trans_lt (lt_of_not_ge hh)
    field_simp
    ring

end UV.Inclusive.Sphere
