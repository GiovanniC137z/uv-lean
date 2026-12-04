import UV.ExpandedFredholmAnalyticNonvanishing
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel

/-! The Fredholm alternative needed by the nuclear determinant argument.

A norm-summable rank-one operator is split into a finite head and a small
tail. The tail is inverted by a Neumann series, and the remaining inverse
is constructed through a finite-dimensional coefficient space. Thus
actual operator injectivity suffices for determinant nonvanishing.

For a physical relative Dirac operator, proving this injectivity still
requires reconstructing the unbounded Dirac domain from its L2 equation.
No such physical identification is asserted in this module.
-/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace UV.ExpandedFredholm

section FiniteRank

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E]

/-- An injective identity-minus-finite-rank map has a bounded right
inverse. The inverse is the explicit finite-dimensional correction
`I + U (I - V U)⁻¹ V`. -/
theorem finite_rank_right_inverse_of_injective (U : E →L[ℂ] F) (V : F →L[ℂ] E)
    (hinj : Function.Injective (fun x : F => x - U (V x))) :
    ∃ R : F →L[ℂ] F, Function.RightInverse R (fun x => x - U (V x)) := by
  let J : E →L[ℂ] E := 1 - V.comp U
  have hJ : Function.Injective J := by
    intro a b hab
    change a - V (U a) = b - V (U b) at hab
    have hU : U a = U b := hinj (by simpa only [map_sub] using congrArg U hab)
    rw [hU] at hab
    simpa only [sub_add_cancel] using congrArg (fun y => y + V (U b)) hab
  let e : E ≃L[ℂ] E := (LinearEquiv.ofInjectiveEndo J.toLinearMap hJ).toContinuousLinearEquiv
  let G : E →L[ℂ] E := e.symm.toContinuousLinearMap
  let R : F →L[ℂ] F := 1 + U.comp (G.comp V)
  refine ⟨R, ?_⟩
  intro x
  have hG : G (V x) - V (U (G (V x))) = V x := e.apply_symm_apply (V x)
  have hU := congrArg U hG
  simp only [map_sub] at hU
  change (x + U (G (V x))) - U (V (x + U (G (V x)))) = x
  rw [map_add, map_add]
  calc
    _ = x + (U (G (V x)) - U (V (U (G (V x))))) - U (V x) := by abel
    _ = x := by rw [hU]; simp

end FiniteRank

section Nuclear

variable {I H : Type*} [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [DecidableEq I] in
/-- Actual injectivity yields a bounded right inverse for identity minus
the norm-summed nuclear operator. No inverse is assumed in the premises. -/
theorem nuclear_right_inverse_of_injective (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    (hinj : Function.Injective (fun x => x - nuclearOperator v u x)) :
    ∃ Q : H →L[ℂ] H, Function.RightInverse Q (fun x => x - nuclearOperator v u x) := by
  have hevent : ∀ᶠ s : Finset I in atTop,
      ‖nuclearOperator v u - nuclearCut v u s‖ < 1 :=
    (nuclear_tail_norm_tendsto v u hs).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨s, hsmall⟩ := hevent.exists
  let A : H →L[ℂ] H := nuclearOperator v u - nuclearCut v u s
  let S : H →L[ℂ] H := 1 - A
  have hUnit : IsUnit S := isUnit_one_sub_of_norm_lt_one hsmall
  obtain ⟨w, hw⟩ := hUnit
  let R : H →L[ℂ] H := ↑(w⁻¹)
  have hSR (x : H) : S (R x) = x := by
    change (S * (↑(w⁻¹) : H →L[ℂ] H)) x = x
    rw [← hw, w.mul_inv]
    rfl
  let V : H →L[ℂ] (s → ℂ) := ContinuousLinearMap.pi (fun i : s => innerSL ℂ (v i))
  let U : (s → ℂ) →L[ℂ] H :=
    ∑ i : s, (ContinuousLinearMap.proj i).smulRight (R (u i))
  have hUV (x : H) : U (V x) = R (nuclearCut v u s x) := by
    simp only [U, V, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, innerSL_apply,
      nuclear_cut_apply, map_sum, map_smul]
    exact Finset.sum_coe_sort s (fun i => inner ℂ (v i) x • R (u i))
  have hfac (x : H) : S (x - R (nuclearCut v u s x)) = x - nuclearOperator v u x := by
    rw [map_sub, hSR]
    simp only [S, A, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    abel
  have hUVinj : Function.Injective (fun x : H => x - U (V x)) := by
    intro x y hxy
    apply hinj
    change x - nuclearOperator v u x = y - nuclearOperator v u y
    rw [← hfac x, ← hfac y]
    simpa only [hUV] using congrArg S hxy
  obtain ⟨Q, hQ⟩ := finite_rank_right_inverse_of_injective U V hUVinj
  refine ⟨Q.comp R, ?_⟩
  intro x
  change Q (R x) - nuclearOperator v u (Q (R x)) = x
  calc
    _ = S (Q (R x) - R (nuclearCut v u s (Q (R x)))) := (hfac _).symm
    _ = S (R x) := congrArg S (by simpa only [hUV] using hQ (R x))
    _ = x := hSR x

omit [DecidableEq I] in
/-- The actual identity-minus-nuclear operator is a unit as soon as it
is injective. The constructed bounded right inverse is also a left
inverse by injectivity. -/
theorem nuclear_identity_sub_isUnit_of_injective (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    (hinj : Function.Injective (fun x => x - nuclearOperator v u x)) :
    IsUnit (1 - nuclearOperator v u) := by
  obtain ⟨R, hR⟩ := nuclear_right_inverse_of_injective v u hs hinj
  let F : H →L[ℂ] H := 1 - nuclearOperator v u
  have hleft (x : H) : R (F x) = x := by
    apply hinj
    exact hR (F x)
  refine ⟨⟨F, R, ?_, ?_⟩, rfl⟩
  · ext x
    exact hR x
  · ext x
    exact hleft x

/-- Nonvanishing of the ordinary nuclear Fredholm determinant from the
actual operator's injectivity, without an inverse or determinant premise. -/
theorem nuclear_det_ne_zero_of_injective (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    (hinj : Function.Injective (fun x => x - nuclearOperator v u x)) :
    SectorPlane.schurNuclearDet v u ≠ 0 :=
  nuclear_det_ne_zero_of_isUnit v u hs (nuclear_identity_sub_isUnit_of_injective v u hs hinj)

end Nuclear

end UV.ExpandedFredholm
