import UV.ThermalPairCAR

/-! Vacuum-to-pair matrix element of the Hermitian CAR current on a
complex Hilbert space. Its finite spin sums are independent of the
occupation-space representation of the two species. -/
noncomputable section
namespace UV.ThermalPair
open UV.SectorPlane ContinuousLinearMap
open scoped ComplexInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hermitian_pair_creation_matrix (u : UnitVector ChargeSpatialMomentum)
    (B D : Fin 2 → H →L[ℂ] H) (pair vacuum : H) (s t : Fin 2) (z : ℂ)
    (vac : ∀ a, B a vacuum=0)
    (extract : ∀ a b, ⟪D b (B a pair),vacuum⟫=if a=s ∧ b=t then z else 0) :
    ⟪pair,(pairCreation u B D+(pairCreation u B D).adjoint) vacuum⟫=spinPair u s t*z := by
  have ann : ⟪pairCreation u B D pair,vacuum⟫=0 := by
    simp only [pairCreation,sum_apply,sum_inner,smul_apply,inner_smul_left,
      comp_apply,adjoint_inner_left,vac,inner_zero_right,mul_zero,Finset.sum_const_zero]
  rw [ContinuousLinearMap.add_apply,inner_add_right,adjoint_inner_right,ann,add_zero]
  simp only [pairCreation,sum_apply,inner_sum,smul_apply,inner_smul_right,comp_apply,adjoint_inner_right,extract]
  fin_cases s <;> fin_cases t <;> simp

end UV.ThermalPair
