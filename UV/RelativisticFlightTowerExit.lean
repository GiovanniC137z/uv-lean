import UV.RelativisticFlightTowerOut

/-! The same terminal estimate applies to either orientation of a marked exit visit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}
variable (D:Hop)

variable {M D}
def outgoing (A:Ribbon M n) (Q:Packet D) {s:Modes Photon n→ℝ} (b:Measurable s):
    Terminal M D n where
  Q:=Q
  fee:=(A.fee D).join (.scalar (√(D.C.ν.real univ)*√((law M D).real univ))
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  val:=rowPacket A Q s
  m:=row_meas A Q b
  pay p a h w:=by
    have r:=fun x=>pow_le_pow_left₀ (norm_nonneg _) (row_cap A Q (s:=s) p x h (Fee.both w).1) 2
    constructor
    · apply Integrable.of_bound (((row_meas A Q b).comp
        (measurable_prodMk_left (x:=p))).norm.pow_const 2).aestronglyMeasurable
        (((A.fee D).due M a p.1*(√(D.C.ν.real univ)*‖Q.vec p.2‖))^2)
      exact .of_forall fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact r x
    refine (integral_mono_of_nonneg (.of_forall fun _=>sq_nonneg _) (integrable_const _)
      (.of_forall r)).trans_eq ?_
    rw [integral_const,smul_eq_mul,Fee.combine,Fee.flat]
    simp only [mul_pow,sq_sqrt measureReal_nonneg]
    ring

end Visits
end Tower
end Model
end UV.OpticalMoment
