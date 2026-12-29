import UV.RelativisticFlightTowerSchur

/-! Quadratic control of the difference from the empty diagonal amplitude, uniformly in the tower. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]
variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm
variable [Countable I]

theorem off_defect :
    ‖(R.offTerms K μ b).det-1‖≤exp (M.T*M.chargeCost K μ)-1 := by
  let A:=R.offTerms K μ b
  have l:‖A.det-1‖≤exp A.weight-1:=
    le_of_tendsto' ((nuclear_section_tendsto A.v A.u A.cost).sub_const (1:ℂ)).norm
      (nuclear_section_sub_one_le _ _ A.cost)
  apply l.trans
  refine sub_le_sub ?_ le_rfl
  rw [exp_le_exp,←M.slab_volume]
  let V:=R.fullEdge K.dagger true
  let U:=R.fullEdge K false
  let ρ:=M.spaceTime μ
  apply le_trans (b:=(squareCost ρ V+squareCost ρ U)/2)
  · have v:=operator_square_columns ρ V b
    have u:=operator_square_columns ρ U b
    have d:=square_adjoint_columns b _ v
    rw [←square_adjoint ρ b,←square_columns ρ b,←d.tsum_add u,←tsum_div_const]
    exact A.cost.tsum_le_tsum (fun i=>by
      change ‖(operator ρ V).adjoint (b i)‖*‖operator ρ U (b i)‖≤
        (‖(operator ρ V).adjoint (b i)‖^2+‖operator ρ U (b i)‖^2)/2
      nlinarith [sq_nonneg (‖(operator ρ V).adjoint (b i)‖-‖operator ρ U (b i)‖)])
      ((d.add u).div_const _)
  have a:=R.total_kernel K.dagger μ true
  rw [M.cost_flip] at a
  have c:=add_le_add a (R.total_kernel K μ false)
  rw [←two_mul] at c
  exact (div_le_iff₀ (by norm_num: (0:ℝ)<2)).mpr (by rw [mul_comm _ 2];exact c)

end Rates
end Tower
end Model
end UV.OpticalMoment
