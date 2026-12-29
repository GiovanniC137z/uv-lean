import UV.RelativisticFlightTowerKernel

/-! The uniform gap controls the outgoing slot after integrating the form inequality at each level. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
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
variable (f:AllStrength.Sample (ℝ × X))

theorem joint_forward :
    M.m*‖R.fullOp K μ false (f.vec (M.spaceTime μ))‖^2 ≤
      RCLike.re ⟪(K.applySpace μ f).vec (M.spaceTime μ),R.fullOp K μ false (f.vec (M.spaceTime μ))⟫ := by
  let a:=K.applySpace μ f
  let b:=R.slotSample K μ false f
  rw [←R.slot_vec,AllStrength.Sample.mass_time,AllStrength.Sample.inner_time,
      ←integral_re (a.inner_time_int M.slab μ b),←integral_const_mul]
  apply integral_mono ((b.mass_time_int M.slab μ).const_mul _) (a.inner_time_int M.slab μ b).re
  intro x
  change M.m*‖(b.atY x).vec M.slab‖^2≤⟪(a.atY x).vec M.slab,(b.atY x).vec M.slab⟫.re
  unfold b
  rw [(R.slot_slice K μ f x).1]
  exact (mul_le_mul_of_nonneg_right (R.lo x) (sq_nonneg _)).trans ((R.band x).time_mass_nonneg _)

theorem joint_backward :
    RCLike.re ⟪(K.applySpace μ f).vec (M.spaceTime μ),R.fullOp K μ true (f.vec (M.spaceTime μ))⟫≤0 := by
  let a:=K.applySpace μ f
  let b:=R.slotSample K μ true f
  rw [←R.slot_vec,AllStrength.Sample.inner_time,←integral_re (a.inner_time_int M.slab μ b)]
  apply integral_nonpos
  intro x
  let h:=(a.atY x).vec M.slab
  change ⟪h,(b.atY x).vec M.slab⟫.re≤0
  have e:⟪h,(R.band x).Qleg h⟫=conj ⟪h,(R.band x).Pleg h⟫ := by
    rw [operator_transpose_pair (R.band x).slab (R.band x).forwardLeg,inner_conj_symm]
  have c:(b.atY x).vec M.slab= -(R.band x).Qleg h :=(R.slot_slice K μ f x).2
  rw [c,inner_neg_right,e,Complex.neg_re,Complex.conj_re]
  exact neg_nonpos.mpr ((mul_nonneg (R.band x).hm.le (sq_nonneg _)).trans ((R.band x).time_mass_nonneg _))

end Rates
end Tower
end Model
end UV.OpticalMoment
