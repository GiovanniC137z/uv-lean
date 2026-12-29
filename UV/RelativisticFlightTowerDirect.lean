import UV.RelativisticFlightTowerPieces
import UV.RelativisticFlightTowerPacket

/-! The elementary line without a pair hop. The level and the spatial momentum are both kept under the absolute value, before contracting the two charged packets. -/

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
theorem packet_sq (Q:Packet D) (y:Site):
    (∫⁻ z:Site × State,‖Q.vec (z.1+y) z.2‖ₑ^2 ∂Measure.count.prod D.C.ν)≤
      ENNReal.ofReal Q.size^2:=by
  have e (k:Site):(∫⁻ i,‖Q.vec k i‖ₑ^2 ∂D.C.ν)=‖Q.vec k‖ₑ^2:=by
    have t:Integrable (fun i=>‖Q.vec k i‖^2) D.C.ν:=
      (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable _).aestronglyMeasurable).mp (Lp.memLp _)
    rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),norm_mass,
      ofReal_integral_eq_lintegral_ofReal t (.of_forall fun i=>sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  apply (lintegral_prod_le _).trans
  simp_rw [e]
  rw [lintegral_count]
  exact ((Equiv.addRight y).tsum_eq (fun k=>‖Q.vec k‖ₑ^2)).le.trans Q.sum

variable (A:Leg M n) (Q R:Packet D) (s t:Modes Photon n→ℝ) (y:Modes Photon n→Site)
def direct (u:Modes Photon n) (z:Site × State):=
  A.value D (u,z.1) (s u) (t u) z.2*(conj (Q.vec (z.1+y u) z.2)*R.vec z.1 z.2)

theorem direct_bound (a:Measurable s) (b:Measurable t) (c:Measurable y):
    Piece M (A.fee.join (Q.fee.join R.fee)) (Measure.count.prod D.C.ν) (direct A Q R s t y):=by
  refine ⟨?_,fun u g h w=>?_⟩
  · refine (A.meas_state D (measurable_fst.prodMk measurable_snd.fst)
      (a.comp measurable_fst) (b.comp measurable_fst) measurable_snd.snd).mul ?_
    exact (Complex.continuous_conj.measurable.comp
      ((measurable_of_countable fun p:Site × State=>Q.vec p.1 p.2).comp
        ((measurable_snd.fst.add (c.comp measurable_fst)).prodMk measurable_snd.snd))).mul
        ((measurable_of_countable fun p:Site × State=>R.vec p.1 p.2).comp measurable_snd)
  have r:(∫⁻ z:Site × State,‖R.vec z.1 z.2‖ₑ^2 ∂Measure.count.prod D.C.ν)≤
      ENNReal.ofReal R.size^2:=by simpa only [add_zero] using packet_sq R 0
  have v:=two_squares (measurable_of_countable _) (measurable_of_countable _) (packet_sq Q (y u)) r
  rw [invoice_join,invoice_join,Packet.fee,Packet.fee]
  simp only [invoice,Fee.flat]
  apply le_trans _ (mul_le_mul' le_rfl v)
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z=>?_
  rw [direct,enorm_mul,enorm_mul,←ofReal_norm_eq_enorm (conj _),Complex.norm_conj,ofReal_norm_eq_enorm]
  exact mul_le_mul' ((ofReal_norm_eq_enorm _).symm.le.trans
    (ENNReal.ofReal_le_ofReal (A.price D _ _ _ _ h (Fee.both w).1))) le_rfl

end Visits
end Tower
end Model
end UV.OpticalMoment
