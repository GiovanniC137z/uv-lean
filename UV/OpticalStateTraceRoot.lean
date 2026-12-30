import UV.OpticalStateTraceCompress

/-! Turn a nonzero positive nuclear operator into a preparation. The complete Hilbert basis need not be enumerated or diagonalize the operator. Only the nonzero columns of its square root are enumerated. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.OpticalMoment.StateTrace

set_option maxHeartbeats 1500000

open UV.WilsonForm.AngularVacuum UV.ThermalPair.Duhamel UV.OpticalMoment.Model
open scoped ComplexInnerProductSpace

variable {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ρ : H →L[ℂ] H} {C : ℝ}
open ContinuousLinearMap

theorem columns (h : NuclearCost J ρ C) (hp : ρ.IsPositive) (hn : ρ ≠ 0) :
    ∃ v : ℕ → H, Summable (fun n => ‖v n‖^2) ∧ (∑' n, ‖v n‖^2) ≤ C ∧
      (∃ n, v n ≠ 0) ∧ Represents v ρ := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  let S := CFC.sqrt ρ
  obtain ⟨f,g,_⟩ := ExpandedHilbertSchmidt.positive_square_root ρ hp
  have r : S.comp S.adjoint = ρ := g
  have l : S.adjoint.comp S = ρ := by rw [show S.adjoint = S from f,←r,show S.adjoint = S from f]
  let F := fun i => S (b i)
  have he (i) : ‖F i‖^2 = ‖⟪b i,ρ (b i)⟫_ℂ‖ := by
    unfold F
    rw [←l,comp_apply,adjoint_inner_right,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
  obtain ⟨hs,hc⟩ := h.diagonal b
  simp_rw [←he] at hs hc
  obtain ⟨v,hit,hv⟩ := compress hs
  have hv' := (hv (fun x => ‖x‖^2) (by simp) _).mpr hs.hasSum
  refine ⟨v,hv'.summable,hv'.tsum_eq.trans_le hc,?_,?_⟩
  · by_contra! hz
    have hj (i) : S (b i) = 0 := by
      by_contra hi
      obtain ⟨n,rfl'⟩ := hit i hi
      exact hi (rfl'.symm.trans (hz n))
    have hh : S = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      have h0 := (b.hasSum_repr x).mapL S
      have h1 : HasSum (fun _ : ι => (0 : H)) (S x) := by simpa only [map_smul,hj,smul_zero] using h0
      exact h1.unique hasSum_zero
    exact hn (by rw [←r,hh]; simp)
  intro z
  apply (hv (fun u => ‖⟪u,z⟫_ℂ‖^2) (by simp) _).mpr
  have a := UV.WilsonForm.AngularVacuum.parseval b (S.adjoint z)
  simp only [adjoint_inner_right] at a
  have t := apply_norm_sq_eq_inner_adjoint_left S.adjoint z
  rw [adjoint_adjoint,r] at t
  rw [t] at a
  exact a

theorem preparation {ρ : State →L[ℂ] State} (h : NuclearCost J ρ C)
    (hp : ρ.IsPositive) (hn : ρ ≠ 0) :
    ∃ d : Preparation, Represents d.v ρ ∧ (∑' n, ‖d.v n‖^2) ≤ C := by
  obtain ⟨v,hs,hc,hv,r⟩ := columns h hp hn
  exact ⟨⟨v,hs,hv⟩,r,hc⟩

end UV.OpticalMoment.StateTrace
