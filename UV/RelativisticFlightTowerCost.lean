import UV.RelativisticFlightTowerKernel

/-! Full level sums in the slice estimates use only the squared Hilbert–Schmidt budget. -/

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

def timeRead (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) := output (M.spaceTime μ) (R.fullEdge K i) f

theorem read_vec (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) :
    (R.timeRead K μ i f).vec (M.spaceTime μ)=R.fullOp K μ i f :=output_vec ..

theorem slice_control (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) (t:ℝ) :
    ‖((R.timeRead K μ i f).atX t).vec μ‖^2≤M.chargeCost K μ*‖f‖^2 := by
  let a:=(R.timeRead K μ i f).atX t
  rw [Magnetic.norm_mass,←M.cost_swap,←integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    ((M.row_integrable K μ).mul_const _) ?_
  filter_upwards [a.rep μ] with x hx
  rw [hx]
  refine (read_sq (M.spaceTime μ) (R.fullEdge K i) (t,x) f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (M.integral_slice K μ x)
  refine ae_of_all _ fun z=>pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖(R.band x).directSlot i t z.1*K.hop z.1 x z.2‖≤_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((R.band x).slot_one ..)

theorem second_control (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) :
    ‖(K.applySpace μ (R.timeRead K.dagger μ i f)).vec (M.spaceTime μ)‖≤M.chargeCost K μ*‖f‖ := by
  have c:=M.chargeCost_nn K μ
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.space_mass,mul_pow,sq (M.chargeCost K μ),mul_assoc]
  change _≤ (∫ t,blockBill K μ t ∂M.slab)*(M.chargeCost K μ*‖f‖^2)
  rw [←integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    ((M.blockBill_int K μ).mul_const _) (ae_of_all _ fun t=>?_)
  dsimp only
  rw [space_action]
  have e:=R.slice_control K.dagger μ i f t
  rw [M.cost_flip] at e
  exact (Magnetic.square_op _ _ _).trans (mul_le_mul_of_nonneg_left e (blockCost_nn K μ t))

end Rates
end Tower
end Model
end UV.OpticalMoment
