import UV.ZeroHeatNuclear

/-! The usual Fredholm determinant of I + T/m agrees with the
positive chiral exhaustion for smooth backgrounds. -/

noncomputable section
open UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks UV.HeatLinkDeterminant
open UV.ExpandedFredholm UV.FurtherCurvatureShell Matrix
open scoped ComplexInnerProductSpace ContDiff
namespace UV.CellSpectrum

set_option maxHeartbeats 1600000

variable (D : ChordFrame) {σ : ℝ} (hs : 0 < σ) (e m : ℝ)
    {A : OSFourSpace → OSFourSpace} (ha : Continuous A)

def sided (u : Bool) (i : HalfIndex) : Fiber D 4 :=
  injectSpin D (spinSlot u i.1) (cellBasis D i.2)

theorem entry_same (u : Bool) (i j : HalfIndex) :
    -⟪sided D u i,minusHop D hs e m ha (sided D u j)⟫ = 0 := by
  rw [sided,sided,minusHop, ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    inner_neg_right,neg_neg,inner_smul_right,inject_inner,full_component,same_component,
    inner_zero_right,mul_zero]

theorem entry_other (u : Bool) (i j : HalfIndex) :
    -⟪sided D u i,minusHop D hs e m ha (sided D (!u) j)⟫ =
      ⟪spinBasis D 2 i,hopping u D.basis hs e m ha (spinBasis D 2 j)⟫ := by
  rw [sided,sided,minusHop,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
    inner_neg_right,neg_neg,inner_smul_right,inject_inner,full_component,
    spin_basis_vector,spin_basis_vector,inject_inner,chiral_component,inner_smul_right]

theorem full_blocks (hp : LatticePeriodic D.basis A) (i j : HalfIndex ⊕ HalfIndex) :
    let U := hopping false D.basis hs e m ha
    let d := spinBasis D 2
    -⟪blockBasis D i,minusHop D hs e m ha (blockBasis D j)⟫ =
      fromBlocks (0 : Matrix HalfIndex HalfIndex ℂ) (fun i j => ⟪d i,(-U.adjoint) (d j)⟫)
        (fun i j => ⟪d i,U (d j)⟫) (0 : Matrix HalfIndex HalfIndex ℂ) i j := by
  intro U d
  have hh : -U.adjoint = hopping true D.basis hs e m ha :=
    (hopping_adjoints hs e m ha hp).symm
  rw [block_vector,block_vector,hh]
  cases i with
  | inl i =>
    cases j with
    | inl j => exact entry_same D hs e m ha true i j
    | inr j => exact entry_other D hs e m ha true i j
  | inr i =>
    cases j with
    | inl j => exact entry_other D hs e m ha false i j
    | inr j => exact entry_same D hs e m ha false i j

theorem full_determinant (hA : ContDiff ℝ ∞ A) (hp : LatticePeriodic D.basis A) :
    let b := spinBasis D 4
    let T := minusHop D hs e m hA.continuous
    let U := hopping false D.basis hs e m hA.continuous
    let d := spinBasis D 2
    Summable (fun i => ‖b i‖ * ‖T (b i)‖) ∧
    nuclearOperator b (fun i => T (b i)) = T ∧
    schurNuclearDet b (fun i => T (b i)) =
      (chiralVacuum (fun i => U (d i)) : ℂ) := by
  intro b T U d
  have hu : Summable (fun i => ‖U (d i)‖^2) := SlabKernel.operator_square_columns _ _ _
  obtain ⟨hn,he⟩ := nuclear_hop D hs e m hA hp
  refine ⟨hn,he,?_⟩
  apply ordinary_agreement d d U hu (blockBasis D) b (fun i => T (b i)) hn
  intro i j
  change -⟪_,nuclearOperator (spinBasis D 4)
    (fun i => minusHop D hs e m hA.continuous (spinBasis D 4 i)) _⟫ = _
  rw [he]
  exact full_blocks D hs e m hA.continuous hp i j

end UV.CellSpectrum