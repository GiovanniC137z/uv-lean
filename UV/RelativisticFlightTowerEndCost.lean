import UV.RelativisticFlightTowerFee
import UV.RelativisticFlightTowerMarks

/-! The fractional gain can depend on the requested moment. All inserted labels remain explicit in the charge and jump bounds. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

def premium (q:ℕ):=1+flightFee M q+timeFee M q
theorem premium_one (q:ℕ):1≤premium M q:=by
  unfold premium
  linarith [flight_nn M q,time_nn M q]
def gain (q:ℕ):ℝ:=1/(2*q+1:ℝ)
theorem gain_pos (q:ℕ):0<gain q:=by unfold gain;positivity

theorem gain_le {a:ℝ} {q:ℕ} (p:0<a) (f:a≤gain q):a≤1 ∧ (2*q:ℕ)*a≤1:=by
  have g:=(le_div_iff₀ (by positivity : 0<(2*q+1:ℝ))).mp f
  push_cast;constructor <;> nlinarith [mul_nonneg p.le (Nat.cast_nonneg q : (0:ℝ)≤q)]

def toll (q:ℕ) (d:M.FlightEnd n):Fee n:=
  Fee.count M d (premium M q) (gain q) (zero_le_one.trans (premium_one M q)) (gain_pos q)

theorem marked_even (d:M.FlightEnd n) (rev:Bool) {s u m a:ℝ} {q:ℕ} (hm:0<m)
    (z:Modes Photon n) (hq:0<q) (p:0<a) (y:a≤(toll M q d).gain):
    (∫⁻ f,‖attached M rev d s u z f‖ₑ^(2*q) ∂Flight.law m M.T)≤
      (ENNReal.ofReal ((toll M q d).due M a z))^(2*q):=by
  have b:=flight_nn M q
  have c:=time_nn M q
  have v:=roof_nn M a (z d.i)
  have k:=premium_one M q
  have o:premium M q≤(premium M q)^(2*q):=le_self_pow₀ k (by omega)
  have j (x:ℝ) (l:x≤premium M q):ENNReal.ofReal (x*cover M a (z d.i)^(2*q))≤
      (ENNReal.ofReal ((toll M q d).due M a z))^(2*q):=by
    rw [toll,Fee.single,←ENNReal.ofReal_pow (mul_nonneg (zero_le_one.trans k) v),mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (l.trans o) (pow_nonneg v _))
  simp_rw [end_norm]
  obtain ⟨f,g⟩:=gain_le (q:=q) p y
  unfold endValue;split
  · exact (spatial_moment M hm s u _ (d.small _) (d.ortho _) hq g).trans
      (j _ (by unfold premium;linarith))
  exact (time_moment M hm f s u _ hq).trans (j _ (by unfold premium;linarith))

end Visits
end Tower
end Model
end UV.OpticalMoment
