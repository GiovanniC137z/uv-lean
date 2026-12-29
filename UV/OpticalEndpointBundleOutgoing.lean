import UV.OpticalEndpointBundleIncoming

/-! The resolvent identity supplies a canonical boundary representative of the dressed output. A missing direct term is retained as zero in the opposite band. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

def which (i:Bool):=if i then K.dagger else K
theorem which_cost (i:Bool) : M.chargeCost (which K i) μ=M.chargeCost K μ:=by
  cases i
  · rfl
  · exact M.cost_flip K μ

theorem split_entry (i j:Bool) (v:Lp ℂ 2 (M.spaceTime μ)) :
    M.invBlock K μ b i j v=(if i=j then v else 0)-
      M.fullOp (which K i) μ i (M.invBlock K μ b (!i) j v) := by
  let x:Lp ℂ 2 (M.spaceTime μ) × Lp ℂ 2 (M.spaceTime μ):=if j then (0,v) else (v,0)
  have u:=(M.off_open K μ b).2 x
  rw [M.block_formula] at u
  simp only [Terms.slots] at u
  rw [eq_sub_iff_add_eq]
  cases i <;> cases j
  · simpa [x,which,fwd,bwd] using congrArg Prod.fst u
  · simpa [x,which,fwd,bwd] using congrArg Prod.fst u
  · simpa [x,which,fwd,bwd] using congrArg Prod.snd u
  · simpa [x,which,fwd,bwd] using congrArg Prod.snd u

def terminalRow (i j:Bool) (t:ℝ) (L:Entry X) :=
  (if i=j then M.endRead L μ j t else 0)-
  (M.endRead (which K i) μ i t).comp (M.dressedSlot K μ b (!i) j j L)

def terminalPrice (L:Entry X):=sqrt (M.chargeCost L μ)+sqrt (M.chargeCost K μ)*
  (M.blockRate K μ*sqrt (M.slab.real univ*M.chargeCost L μ))

theorem terminal_bound (i j:Bool) (t:ℝ) (L:Entry X) :
    ‖M.terminalRow K μ b i j t L‖≤M.terminalPrice K μ L := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split
    · exact M.endRead_norm L μ j t
    · rw [norm_zero];exact sqrt_nonneg _
  · have h:=M.endRead_norm (which K i) μ i t
    rw [M.which_cost] at h
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h ((norm_mul_le _ _).trans
        (mul_le_mul (M.block_bound K μ b _ _) (M.slot_op L μ _) (norm_nonneg _)
          (zero_le_one.trans (M.blockRate_one K μ)))) (norm_nonneg _) (sqrt_nonneg _))

theorem outgoing_bound (i j:Bool) (t:ℝ) (L:Entry X) (v:Lp ℂ 2 μ) :
    ‖(M.terminalRow K μ b i j t L).adjoint v‖≤M.terminalPrice K μ L*‖v‖ := by
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul_of_nonneg_right (M.terminal_bound K μ b i j t L) (norm_nonneg _)

end Model

end UV.OpticalMoment
