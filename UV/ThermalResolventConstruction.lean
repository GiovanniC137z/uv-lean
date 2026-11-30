import UV.UnboundedSourceInverse
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Normed.Ring.Units

/-! A compact-resolvent realization on the free operator domain. The
relative perturbation acts on the range of the free resolvent. The inverse
is an unbounded operator with its full adjoint domain. -/
noncomputable section

namespace UV.ThermalPair
open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Inverting the bounded graph perturbation after the free resolvent gives
the shifted Hamiltonian on exactly the same operator domain. -/
theorem compact_perturbed_inverse
    (D B : H →L[ℂ] H) (hD : Function.Injective D) (hc : IsCompactOperator D)
    (hB : ‖B‖ < 1)
    (sym : ∀ x y : H, ⟪D x, y + B y⟫ = ⟪x + B x,D y⟫)
    (pos : ∀ x : H, 0 ≤ (⟪D x,x+B x⟫).re) :
    ∃ (R : H →L[ℂ] H) (hR : Function.Injective R),
      IsSelfAdjoint R ∧ IsCompactOperator R ∧ (∀ x, 0 ≤ (⟪x,R x⟫).re) ∧
      IsSelfAdjoint (sourceRangeInverse R hR) ∧
      (sourceRangeInverse R hR).domain = LinearMap.range D.toLinearMap ∧
      ∀ x : H, ∃ hx : D x ∈ (sourceRangeInverse R hR).domain,
        sourceRangeInverse R hR ⟨D x,hx⟩ = x+B x := by
  let U := (Units.oneSub (-B) (by simpa using hB) : (H →L[ℂ] H)ˣ)
  let S : H →L[ℂ] H := ↑U⁻¹
  have hU : (U : H →L[ℂ] H) = 1+B := by
    change 1- -B = 1+B
    rw [sub_neg_eq_add]
  have hleft (x : H) : S (x+B x)=x := by
    have h : S * (1+B) = 1 := by rw [←hU]; exact Units.inv_mul U
    exact congrArg (fun f : H →L[ℂ] H => f x) h
  have hright (x : H) : S x+B (S x)=x := by
    have h : (1+B) * S = 1 := by rw [←hU]; exact Units.mul_inv U
    exact congrArg (fun f : H →L[ℂ] H => f x) h
  have hinj : Function.Injective S := by
    intro x y he
    rw [←hright x, ←hright y, he]
  let R := D.comp S
  have hR := hD.comp hinj
  have hself : IsSelfAdjoint R :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (by
      intro x y
      have h := sym (S x) (S y)
      rw [hright,hright] at h
      exact h)
  have hpos (x : H) : 0 ≤ (⟪x,R x⟫).re := by
    have h := pos (S x)
    rw [hright] at h
    rw [←inner_conj_symm,Complex.conj_re]
    exact h
  refine ⟨R,hR,hself,hc.comp_clm S,hpos,sourceRangeInverse_selfAdjoint hself hR,?_,?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨S x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨x+B x,by change D (S (x+B x))=D x; rw [hleft]⟩
  · intro x
    have e : R (x+B x)=D x := congrArg D (hleft x)
    refine ⟨⟨_,e⟩,?_⟩
    exact hR ((sourceRangeInverse_left R hR ⟨D x,⟨_,e⟩⟩).trans e.symm)

end UV.ThermalPair
