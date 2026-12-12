import UV.ContinuationSectorPlane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Oriented carrier balance and the antiverse adjoint law. -/
noncomputable section
namespace UV.SectorPlane
open Set
open scoped ComplexInnerProductSpace ComplexConjugate

section Balance
variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both lists are transported to the same unit carrier. No positivity
of off-shell coefficients or unsigned cut routing is used. -/
def finalDirected (u : UnitVector E) (N : Finset ι) (A : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) : E :=
  (∑ i ∈ N, (sectorSign .N*x i) • u.val) + ∑ i ∈ A, (sectorSign .A*y i) • u.val

theorem creation_balance (u : UnitVector E) (N : Finset ι) (A : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) :
    finalDirected u N A x y = ((∑ i ∈ N,x i)-(∑ i ∈ A,y i)) • u.val ∧
    (finalDirected u N A x y = 0 ↔ ∑ i ∈ N,x i = ∑ i ∈ A,y i) := by
  have e : finalDirected u N A x y = ((∑ i ∈ N,x i)-(∑ i ∈ A,y i)) • u.val := by
    rw [sub_smul, Finset.sum_smul, Finset.sum_smul]
    simp [finalDirected,sectorSign,sub_eq_add_neg]
  have ne : u.val ≠ 0 := by
    intro h
    have := u.property
    rw [h,norm_zero] at this
    exact zero_ne_one this
  exact ⟨e,by rw [e,smul_eq_zero,or_iff_left ne,sub_eq_zero]⟩

theorem creation_requires_both (u : UnitVector E) (N : Finset ι) (A : Finset κ)
    (x : ι → ℝ) (y : κ → ℝ) (hx : ∀ i ∈ N, 0<x i) (hy : ∀ i ∈ A, 0<y i)
    (nonempty : N.Nonempty ∨ A.Nonempty) (initial : E) (vacuum : initial=0)
    (conserved : finalDirected u N A x y = initial) :
    N.Nonempty ∧ A.Nonempty := by
  have eq := (creation_balance u N A x y).2.mp (conserved.trans vacuum)
  rcases nonempty with n|a
  · refine ⟨n,?_⟩
    by_contra h
    have pos := Finset.sum_pos hx n
    rw [eq,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at pos
    exact lt_irrefl _ pos
  · refine ⟨?_,a⟩
    by_contra h
    have pos := Finset.sum_pos hy a
    rw [←eq,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at pos
    exact lt_irrefl _ pos

end Balance

section Adjoint
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two admitted solutions of the same carrier equation. The ascending
solution is initialized at −R with the physical A final state and the
descending solution at R with the physical A initial state. Differentiation
is in the same increasing coordinate for both paths. A possibly unbounded
generator needs only its symmetry pairing along the two domain paths. -/
theorem antiverse_adjoint {R : ℝ} (hr : 0 ≤ R)
    (Uplus Uminus : H → H) (i f : H) (Y : ℝ → H → H)
    (p q : ℝ → H)
    (init : p (-R)=f) (out : p R=Uplus f)
    (rev : q R=i) (back : q (-R)=Uminus i)
    (hp : ∀ t ∈ Icc (-R) R, HasDerivWithinAt p (-Complex.I • Y t (p t)) (Icc (-R) R) t)
    (hq : ∀ t ∈ Icc (-R) R, HasDerivWithinAt q (-Complex.I • Y t (q t)) (Icc (-R) R) t)
    (sym : ∀ t ∈ Icc (-R) R, ⟪p t,Y t (q t)⟫ = ⟪Y t (p t),q t⟫) :
    ⟪f,Uminus i⟫ = conj ⟪i,Uplus f⟫ := by
  have h (t) (ht : t∈Icc (-R) R) :
      HasDerivWithinAt (fun t => ⟪p t,q t⟫) 0 (Icc (-R) R) t := by
    simpa only [inner_smul_right,inner_smul_left,sym t ht,map_neg,Complex.conj_I,
      neg_neg,neg_mul,neg_add_cancel] using (hp t ht).inner ℂ (hq t ht)
  have le : -R ≤ R := by linarith
  have bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f':=fun _=> (0:ℂ))
    (C:=0) h (fun _ _=>by simp) (convex_Icc (-R) R) (left_mem_Icc.mpr le)
    (right_mem_Icc.mpr le)
  rw [zero_mul] at bd
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bd (norm_nonneg _)))
  rw [rev,out,init,back] at eq
  rw [inner_conj_symm, eq]

end Adjoint
end UV.SectorPlane
