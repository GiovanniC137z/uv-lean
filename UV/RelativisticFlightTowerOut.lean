import UV.RelativisticFlightTowerPacket

/-! Outgoing contraction with a packet on the full internal space. The inverse weight in each kernel is precisely the one removed by the physical basis vector. -/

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
theorem l1 (q:D.C.H):(∫ i,‖q i‖ ∂D.C.ν)≤√(D.C.ν.real univ)*‖q‖:=by
  have t:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=D.C.ν) Real.HolderConjugate.two_two
    (f:=fun _=>1) (g:=fun i=>‖q i‖) (.of_forall fun _=>zero_le_one)
    (.of_forall fun _=>norm_nonneg _) (memLp_const _)
    (by simpa using (Lp.memLp q).norm)
  simpa only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one,rpow_two,
    ←sqrt_eq_rpow,←norm_mass,sqrt_sq (norm_nonneg _)] using t

variable (A:Ribbon M n) (Q:Packet D) {s:Modes Photon n→ℝ}
def rowPacket (s:Modes Photon n→ℝ) (p:Shot n) (x:Point):=
  ∫ i,conj (A.entry D p (s p.1,i) x)*Q.vec p.2 i ∂D.C.ν

theorem row_meas (b:Measurable s):Measurable (Function.uncurry (rowPacket A Q s)):=by
  have w:Measurable (fun z:(Shot n × Point) × State=>
      conj (A.entry D z.1.1 (s z.1.1.1,z.2) z.1.2)*Q.vec z.1.1.2 z.2):=
    (Complex.continuous_conj.measurable.comp (A.entry_m D measurable_fst.fst
      ((b.comp measurable_fst.fst.fst).prodMk measurable_snd) measurable_fst.snd)).mul
      ((measurable_of_countable fun q:Site × State=>Q.vec q.1 q.2).comp
        (measurable_fst.fst.snd.prodMk measurable_snd))
  exact w.stronglyMeasurable.integral_prod_right'.measurable

theorem row_cap (p:Shot n) (x:Point) {a:ℝ} (h:0<a) (y:a≤(A.fee D).gain):
    ‖rowPacket A Q s p x‖≤(A.fee D).due M a p.1*(√(D.C.ν.real univ)*‖Q.vec p.2‖):=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (l1 (Q.vec p.2)) (Fee.paid ..))
  rw [←integral_const_mul]
  apply norm_integral_le_of_norm_le (((Lp.memLp (Q.vec p.2)).integrable (by norm_num)).norm.const_mul _)
  refine .of_forall fun i=>?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right ((A.bound D p _ _ h y).trans
    (mul_le_of_le_one_right (Fee.paid ..) (A.hop.tails_le ..))) (norm_nonneg _)

end Visits
end Tower
end Model
end UV.OpticalMoment
