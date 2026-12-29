import UV.RelativisticFlightEnd

/-! Uniform bound for a mark with either time orientation and either incidence of a Wick pair. All parameters are jointly measurable before any integration. -/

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
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}

theorem flightTrans_m {Y:Type} [MeasurableSpace Y] {p:Y→M.Path} {s u:Y→ℝ}
    {z:Y→Photon} {f:Y→Flight.Track} {v:Y→S}
    (a:Measurable p) (b:Measurable s) (c:Measurable u) (d:Measurable z) (r:Measurable v)
    (e:Measurable f):
    Measurable (fun y=>M.flightTrans (p y) (s y) (u y) (z y) (v y) (f y)):=by
  have k:Measurable (fun y=>M.momentum (z y).1):=(measurable_of_countable _).comp d.fst
  exact (Complex.continuous_ofReal.measurable.comp (M.lineT_m d).sqrt).mul
    (current_joint (W:=fun y x=>M.gateAt (p y) (s y) (u y) (z y) x.1) k r
      (M.gateAt_m (a.comp measurable_fst) measurable_snd.fst (d.comp measurable_fst)
        (b.comp measurable_fst) (c.comp measurable_fst)) e)

def endPremium (q:ℕ) (p:M.Path):=1+M.flightPrice q p+M.chargePrice q
theorem premium_paid (q:ℕ):M.Affordable (M.endPremium q):=
  ((M.fixed_afford zero_le_one).add (M.flightPrice_afford q)).add
    (M.fixed_afford (M.chargePrice_nn q))

namespace FlightEnd
variable {M} (d:M.FlightEnd n) (rev:Bool)
variable {Y:Type} [MeasurableSpace Y] {z:Y→Modes Photon n} {p:Y→M.Path} {s u:Y→ℝ}
    {f:Y→Flight.Track}
theorem currentAt_m (a:Measurable p) (b:Measurable s) (c:Measurable u)
    (r:Measurable z) (e:Measurable f):
    Measurable (fun y=>d.currentAt (p y) (s y) (u y) (z y) (f y)):=by
  have v:Measurable (fun y=>z y d.i):=(measurable_pi_apply d.i).comp r
  unfold currentAt;split
  · exact M.flightTrans_m a b c v ((measurable_of_countable d.e).comp v.fst) e
  exact M.flightCharge_m a b c v e

theorem field_m (a:Measurable p) (b:Measurable s) (c:Measurable u)
    (r:Measurable z) (e:Measurable f):
    Measurable (fun y=>d.field rev (p y) (s y) (u y) (z y) (f y)):=by
  have k:Measurable (fun y=>if rev then u y else s y):=by split <;> assumption
  exact measurable_const.mul (d.signed_m ((cis_ct.measurable.comp (dot_m
    (Flight.path_m e k) (d.phase_m r)).neg).mul (d.currentAt_m a b c r e)))

theorem field_even (P:M.Path) (hp:M.inside P) (w:Gap.envelope P≠⊤) {s u m:ℝ}
    (hm:0<m) (hs:0≤s) (hu:u≤M.T) (z:Modes Photon n) {q:ℕ} (hq:0<q):
    (∫⁻ f,‖d.field rev P s u z f‖ₑ^(2*q) ∂Flight.law m M.T)≤
      (ENNReal.ofReal (M.endPremium q P*M.flightRoof P hp w (z d.i)))^(2*q):=by
  have a:=(M.flightPrice_afford q).2.1 P
  have b:=M.chargePrice_nn q
  have v:=M.flightRoof_nn P hp w (z d.i)
  have k:1≤M.endPremium q P:=by unfold endPremium;linarith
  have o:M.endPremium q P≤(M.endPremium q P)^(2*q):=le_self_pow₀ k (by omega)
  have j (x:ℝ) (l:x≤M.endPremium q P):ENNReal.ofReal (x*M.flightRoof P hp w (z d.i)^(2*q))≤
      (ENNReal.ofReal (M.endPremium q P*M.flightRoof P hp w (z d.i)))^(2*q):=by
    rw [←ENNReal.ofReal_pow (mul_nonneg (zero_le_one.trans k) v),mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (l.trans o) (pow_nonneg v _))
  simp_rw [d.field_cost]
  unfold currentAt;split
  · exact (M.flight_moment P hp w hm hs hu _ (d.small _) (d.ortho _) hq).trans
      (j _ (by unfold endPremium;linarith))
  exact (M.charge_moment P hp w hm hs hu _ hq).trans (j _ (by unfold endPremium;linarith))

end FlightEnd

end Model

end UV.OpticalMoment
