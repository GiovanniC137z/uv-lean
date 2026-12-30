import UV.OpticalStateTraceRoot

/-! The diagonal test for a positive state reconstructs the full operator, including the off-diagonal matrix elements. The rank-one series converges in operator norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : H →L[ℂ] H} {v : ℕ → H}
open ContinuousLinearMap

theorem reconstruct (hp : ρ.IsPositive) (hs : Summable (fun i => ‖v i‖^2))
    (hr : Represents v ρ) :
    HasSum (fun i => (innerSL ℂ (v i)).smulRight (v i)) ρ := by
  let F := fun i => (innerSL ℂ (v i)).smulRight (v i)
  have sf : Summable F := hs.of_norm_bounded fun i => by
    simp [F,norm_smulRight_apply,pow_two]
  let T := ∑' i,F i
  suffices e : T = ρ by rw [← e]; exact sf.hasSum
  have k (z : H) : ⟪T z,z⟫_ℂ = ⟪ρ z,z⟫_ℂ := by
    have p : HasSum (fun i => ‖⟪v i,z⟫_ℂ‖^2) (⟪ρ z,z⟫_ℂ).re := hr z
    have q := (innerSL ℂ z).hasSum ((ContinuousLinearMap.apply ℂ H z).hasSum sf.hasSum)
    have b : HasSum (fun i => (↑(‖⟪v i,z⟫_ℂ‖^2) : ℂ)) ⟪z,T z⟫_ℂ := by
      refine q.congr_fun fun i => ?_
      symm
      change ⟪z,⟪v i,z⟫_ℂ • v i⟫_ℂ = _
      rw [inner_smul_right,←inner_conj_symm (𝕜 := ℂ) z (v i),Complex.mul_conj',
        Complex.ofReal_pow]
    have r : ((⟪ρ z,z⟫_ℂ).re : ℂ) = ⟪ρ z,z⟫_ℂ :=
      (isSelfAdjoint_iff_isSymmetric.mp hp.1).coe_re_inner_apply_self z
    have t : ⟪z,T z⟫_ℂ = ⟪ρ z,z⟫_ℂ := (b.unique (Complex.ofRealCLM.hasSum p)).trans r
    rw [←inner_conj_symm (𝕜 := ℂ) (T z) z,t,inner_conj_symm,←hp.inner_left_eq_inner_right]
  have g : T.toLinearMap - ρ.toLinearMap = 0 := by
    apply (inner_map_self_eq_zero _).mp
    intro z
    change ⟪T z - ρ z,z⟫_ℂ = 0
    rw [inner_sub_left,k,sub_self]
  exact ContinuousLinearMap.ext (fun z => LinearMap.congr_fun (sub_eq_zero.mp g) z)

theorem column_cost (hp : ρ.IsPositive) (hs : Summable (fun i => ‖v i‖^2))
    (hr : Represents v ρ) : NuclearCost ℕ ρ (∑' i, ‖v i‖^2) := by
  refine ⟨v,v,?_,?_,reconstruct hp hs hr⟩
  · simpa only [pow_two] using hs
  · simp only [pow_two,le_refl]

end UV.OpticalMoment.StateTrace
