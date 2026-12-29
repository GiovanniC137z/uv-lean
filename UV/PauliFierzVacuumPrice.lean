import UV.PauliFierzExpansion

/-! The actual vacuum image has a depth-integrable norm to all finite powers, even for nonconstant measurable widths. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

theorem image_paid :
    ∃ C:Slot→ℝ,Paid C ∧ ∀ x,‖B.H x e v‖≤C x:=by
  have h:=Family.vac (measurable_id (α:=Slot))
  obtain ⟨F,f,a⟩:=(h.single B).norm_bound
  obtain ⟨G,g,b⟩:=(h.contact B).norm_bound
  refine ⟨_,Paid.add (.fixed (norm_nonneg (B.energy_test vacuum).ket))
    (.add (.mul (.fixed (norm_nonneg e)) f) (.mul (.fixed (norm_nonneg (e^2))) g)),fun x=>?_⟩
  have p:=B.splitting x e vacuum
  rw [sub_eq_iff_eq_add',←B.free_act x vacuum] at p
  unfold v
  rw [p]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  rw [norm_neg]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (a x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (b x) (norm_nonneg _))

theorem price_mean : ∃ C:Slot→ℝ,Paid C ∧ ∀ x,B.mean x e≤C x:=by
  obtain ⟨C,p,b⟩:=B.image_paid e
  refine ⟨C,p,fun x=>?_⟩
  rw [←expectation]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  rw [v_norm,one_mul];exact b x

theorem price_second (c:ℝ) : ∃ C:Slot→ℝ,Paid C ∧ ∀ x,‖B.H x e v - c • v‖^2≤C x:=by
  obtain ⟨C,p,b⟩:=B.image_paid e
  exact ⟨_,(p.add (.fixed (norm_nonneg (c • v)))).pow 2,fun x=>
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add (b x) le_rfl)) 2⟩

end Charge

end UV.PauliFierz
