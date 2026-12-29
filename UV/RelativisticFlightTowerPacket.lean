import UV.RelativisticFlightTowerPrice

/-! A spatially square-summable packet of arbitrary internal states. Neither a truncation to finitely many channels nor point evaluation of an L² function on the time slab is required. -/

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

structure Packet (D:Hop) where
  vec:Site→D.C.H
  size:ℝ
  nn:0≤size
  sum:summed (fun k=>‖vec k‖ₑ) (ENNReal.ofReal size)

def Packet.fee {D:Hop} (Q:Packet D):Fee n:=Fee.scalar Q.size Q.nn

structure Terminal (M:Model) (D:Hop) (n:ℕ) where
  Q:Packet D
  fee:Fee n
  val:Shot n→Point→ℂ
  m:Measurable (Function.uncurry val)
  pay:∀ p a,0<a→a≤fee.gain→
    Integrable (fun x=>‖val p x‖^2) (law M D) ∧
    (∫ x,‖val p x‖^2 ∂law M D)≤(fee.due M a p.1*‖Q.vec p.2‖)^2

namespace Terminal
variable {M D} (A:Terminal M D n)

theorem mem (p:Shot n):MemLp (A.val p) 2 (law M D):=
  (memLp_two_iff_integrable_sq_norm
    (A.m.comp (measurable_prodMk_left (x:=p))).aestronglyMeasurable).mpr
    (A.pay p _ A.fee.pos le_rfl).1

def slot (p:Shot n):D.Film M:=(A.mem p).toLp _
def total:=A.fee.join A.Q.fee

theorem strong:StronglyMeasurable A.slot:=by
  apply from_coordinates (D.film M)
  intro i
  have e (z:Shot n):inner ℂ (D.film M i) (A.slot z)=
      ∫ x,A.val z x*conj (D.film M i x) ∂law M D:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(A.mem z).coeFn_toLp] with x hx
    rw [RCLike.inner_apply,slot,hx]
  simp_rw [e]
  exact (A.m.mul (Complex.continuous_conj.measurable.comp
    ((Lp.stronglyMeasurable _).measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem tip:SceneTip M D A.total A.slot:=by
  refine ⟨A.strong,fun u a h w=>?_⟩
  have r:invoice M A.Q.fee a u=ENNReal.ofReal A.Q.size:=by rw [invoice,Packet.fee,Fee.flat]
  rw [total,invoice_join,r]
  apply le_trans _ (A.Q.sum.times (invoice M A.fee a u))
  apply ENNReal.tsum_le_tsum
  intro k
  apply ENNReal.pow_le_pow_left
  change ‖A.slot (u,k)‖ₑ≤ invoice M A.fee a u*‖A.Q.vec k‖ₑ
  rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm,invoice,←ENNReal.ofReal_mul (Fee.paid ..)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_pow_le_pow_left₀ (by decide: (2:ℕ)≠0) (mul_nonneg (Fee.paid ..) (norm_nonneg _))
  rw [norm_mass]
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (A.pay (u,k) a h (Fee.both w).1).2
  filter_upwards [(A.mem (u,k)).coeFn_toLp] with x e using by rw [slot,e]

end Terminal

end Visits
end Tower
end Model
end UV.OpticalMoment
