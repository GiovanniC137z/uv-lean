import UV.OpticalAngularVacuumIntrinsic
import UV.OpticalEndpointQuotientResult
import UV.ThermalDuhamelDiagonal

/-! A summable square family, even on an arbitrary index type, has only countably many nonzero vectors. Reindex just that support. The resulting sequence works for every zero-preserving readout simultaneously. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {H ι : Type} [NormedAddCommGroup H] {f : ι → H}


theorem compress (h : Summable (fun i => ‖f i‖^2)) :
    ∃ v : ℕ → H, (∀ i, f i ≠ 0 → ∃ n, v n = f i) ∧
      ∀ (p : H → ℝ), p 0 = 0 → ∀ c : ℝ,
        HasSum (fun n => p (v n)) c ↔ HasSum (fun i => p (f i)) c := by
  let S := Function.support f
  have hc : Set.Countable S := by
    apply h.countable_support.mono
    intro i hi
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  letI : Countable S := hc.to_subtype
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat S
  let r := fun i : S => f i.val
  let v := Function.extend g r (0 : ℕ → H)
  refine ⟨v,fun i hi => ⟨g ⟨i,hi⟩,hg.extend_apply r _ _⟩,?_⟩
  intro p hp c
  have he : (fun n => p (v n)) = Function.extend g (p ∘ r) 0 := by
    funext n
    by_cases hn : ∃ i, g i = n
    · obtain ⟨i,rfl⟩ := hn
      simp only [v,hg.extend_apply,Function.comp_apply]
    simp only [v,Function.extend_apply' _ _ _ hn,Pi.zero_apply,hp]
  rw [he,hasSum_extend_zero hg]
  have hs : Function.support (fun i => p (f i)) ⊆ S := by
    intro i hi
    change f i ≠ 0
    intro hz
    exact hi ((congrArg p hz).trans hp)
  exact hasSum_subtype_iff_of_support_subset hs

end UV.OpticalMoment.StateTrace
