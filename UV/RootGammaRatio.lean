import UV.RootMidpointTail
import UV.SewnScalarLimit

/-! Factorization at a moving positive threshold. The translated
remainder admits two fixed integrable comparisons on every z ≥ b > 0. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace UV.RootVisits

def translated (a z u : ℝ) := (1+u/z)^(a-1)*exp (-u)
def ratio (a z : ℝ) := ∫ u in Ioi (0:ℝ), translated a z u

theorem translated_pos {u z : ℝ} (hz : 0 < z) (hu : 0 < u) (a : ℝ) :
    0 < translated a z u := by unfold translated; positivity

theorem gamma_translate {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    IntegrableOn (translated a z) (Ioi 0) ∧
    upperIncompleteGamma a z = z^(a-1)*exp (-z)*ratio a z := by
  let g := fun x : ℝ => x^(a-1) * exp (-x)
  have hi : IntegrableOn g (Ioi z) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=a-1) (b:=1)
      (by linarith) le_rfl zero_lt_one
    simp only [rpow_one,neg_one_mul] at h
    exact h.mono_set (Ioi_subset_Ioi hz.le)
  have he : (fun x => z+x) '' Ioi (0:ℝ) = Ioi z := by
    ext x
    simp only [mem_image,mem_Ioi]
    constructor
    · rintro ⟨u,e,rfl⟩;linarith
    exact fun h => ⟨x-z,by linarith,by ring⟩
  have d (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun y => z+y) 1 (Ioi 0) x :=
    ((hasDerivAt_id' x).const_add z).hasDerivWithinAt
  have inj : InjOn (fun y => z+y) (Ioi (0:ℝ)) := fun _ _ _ _ e => add_left_cancel e
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d inj g
  have j := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d inj g
  simp only [he,abs_one,one_smul] at h j
  let B := z^(a-1)*exp (-z)
  have hb : 0 < B := by unfold B;positivity
  have e : EqOn (fun u => g (z+u)) (fun u => B*translated a z u) (Ioi 0) := by
    intro u hu
    have hp : 0 < u := hu
    dsimp only [g,B,translated]
    rw [show z+u=z*(1+u/z) by field_simp,mul_rpow hz.le (by positivity),
      show z*(1+u/z)=z+u by field_simp,neg_add,exp_add]
    ring
  have hK := IntegrableOn.congr_fun (j.mp hi) e measurableSet_Ioi
  refine ⟨?_,?_⟩
  · refine IntegrableOn.congr_fun (hK.const_mul B⁻¹) (fun u _ => ?_) measurableSet_Ioi
    exact inv_mul_cancel_left₀ hb.ne' _
  rw [setIntegral_congr_fun measurableSet_Ioi e,integral_const_mul] at h
  exact h

theorem gamma_compare {b z u : ℝ} (hb : 0 < b) (hz : b ≤ z) (hu : 0 < u) (a : ℝ) :
    min (translated a b u) (exp (-u)) ≤ translated a z u ∧
    translated a z u ≤ translated a b u + exp (-u) := by
  have hp := hb.trans_le hz
  have he := translated_pos hb hu a
  have h : 1+u/z ≤ 1+u/b :=
    add_le_add le_rfl (div_le_div_of_nonneg_left hu.le hb hz)
  have hx : 1 ≤ 1+u/z := le_add_of_nonneg_right (by positivity)
  rcases le_total 0 (a-1) with e|e
  · refine ⟨(min_le_right _ _).trans (le_mul_of_one_le_left (exp_pos _).le
      (one_le_rpow hx e)),?_⟩
    exact (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h e)
      (exp_pos _).le).trans (le_add_of_nonneg_right (exp_pos _).le)
  refine ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (by positivity) h e) (exp_pos _).le),?_⟩
  exact (mul_le_of_le_one_left (exp_pos _).le (rpow_le_one_of_one_le_of_nonpos hx e)).trans
    (le_add_of_nonneg_left he.le)

theorem gamma_uniform {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ l r : ℝ, 0 < l ∧ 0 < r ∧ ∀ z ≥ b, l ≤ ratio a z ∧ ratio a z ≤ r := by
  have i := (gamma_translate ha hb).1
  have h := integrableOn_exp_neg_Ioi 0
  have p (u : ℝ) (hu : 0 < u) := translated_pos hb hu a
  have q := UV.SewnScalar.positive_integral (i.inf h) (fun u hu => lt_min (p u hu) (exp_pos _))
  have t := UV.SewnScalar.positive_integral (i.add h) (fun u hu => add_pos (p u hu) (exp_pos _))
  refine ⟨_,_,q,t,fun z hz => ?_⟩
  have j := (gamma_translate ha (hb.trans_le hz)).1
  exact ⟨integral_mono_ae (i.inf h) j ((ae_restrict_mem measurableSet_Ioi).mono
    (fun _ hu => (gamma_compare hb hz hu a).1)),integral_mono_ae j (i.add h)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu => (gamma_compare hb hz hu a).2)⟩

end UV.RootVisits
