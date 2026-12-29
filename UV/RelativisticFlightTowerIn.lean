import UV.RelativisticFlightTowerPacket

/-! An incoming external packet propagates in each of its own mass channels. Its time integral is bounded uniformly in the insertion time. -/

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
def incoming (F:Leg M n) (Q:Packet D) {s:Modes Photon n→ℝ} (b:Measurable s):
    Terminal M D n where
  Q:=Q
  fee:=F.fee.join (.scalar (√(M.slab.real univ)) (sqrt_nonneg _))
  val p x:=F.value D p x.1 (s p.1) x.2*Q.vec p.2 x.2
  m:=(F.meas_state D measurable_fst measurable_snd.fst (b.comp measurable_fst.fst)
    measurable_snd.snd).mul ((measurable_of_countable fun q:Site × State=>Q.vec q.1 q.2).comp
      (measurable_fst.snd.prodMk measurable_snd.snd))
  pay p a h w:=by
    let q:=Q.vec p.2
    let c:=F.fee.due M a p.1
    have t:Integrable (fun i=>‖q i‖^2) D.C.ν:=
      (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable q).aestronglyMeasurable).mp (Lp.memLp q)
    have i:Integrable (fun x:Point=>c^2*‖q x.2‖^2) (law M D):=(t.comp_snd M.slab).const_mul _
    have r (x:Point):‖F.value D p x.1 (s p.1) x.2*q x.2‖^2≤c^2*‖q x.2‖^2:=by
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (F.price D _ _ _ _ h (Fee.both w).1) _) (sq_nonneg _)
    constructor
    · apply i.mono'
      · exact (((F.meas_state D (z:=fun _=>p) (s:=fun _=>s p.1) measurable_const
          measurable_fst measurable_const measurable_snd).mul
          ((measurable_of_countable q).comp measurable_snd)).norm.pow_const 2).aestronglyMeasurable
      exact .of_forall fun x=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact r x
    refine (integral_mono_of_nonneg (.of_forall fun _=>sq_nonneg _) i (.of_forall r)).trans_eq ?_
    rw [integral_const_mul,integral_fun_snd (fun i=>‖q i‖^2),smul_eq_mul,←norm_mass,
      Fee.combine,Fee.flat,mul_pow,mul_pow,sq_sqrt measureReal_nonneg]
    unfold c q
    ring

end Visits
end Tower
end Model
end UV.OpticalMoment
