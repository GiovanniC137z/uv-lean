import UV.RelativisticFlightTowerGate
import UV.RelativisticFlightTowerReserves

/-! Exact transverse line segment current. The angular cancellation is performed before estimates, and all mass dependence drops out. -/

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

def spatial (s u:ℝ) (z:Photon) (e:S) (f:Flight.Track):=
  (√(M.lineT z):ℂ)*Flight.current (M.momentum z.1) e (signal M s u z) f

def raised (a:ℝ) (s u:ℝ) (z:Photon) (e:S) (f:Flight.Track):=
  let p:=M.momentum z.1
  ((L p^a:ℝ):ℂ)*((L p:ℂ)*Flight.current p e (signal M s u z) f)

theorem split (a:ℝ) (s u:ℝ) (z:Photon) (e:S) (f:Flight.Track):
    spatial M s u z e f=
      ((tail a (M.momentum z.1)*√(M.lineT z):ℝ):ℂ)*raised M a s u z e f:=by
  let p:=M.momentum z.1
  have h:tail a p*(L p^a*L p)=1:=by
    rw [tail,Real.rpow_neg (L_pos _).le,←Real.rpow_add_one (L_pos p).ne',add_comm,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (L_pos _) _).ne']
  unfold spatial raised
  rw [Complex.ofReal_mul,←mul_assoc _ (L p:ℂ) _]
  have r:=congrArg Complex.ofReal h
  push_cast at r
  dsimp only [p] at r
  linear_combination -(√(M.lineT z):ℂ)*Flight.current (M.momentum z.1) e (signal M s u z) f*r

theorem price {m:ℝ} (hm:0<m) (s u:ℝ) (z:Photon) (k:z.1≠0) {e:S}
    (h:‖e‖≤1) (o:⟪M.momentum z.1,e⟫=0) (hn:0<n):
    (∫⁻ f,‖(L (M.momentum z.1):ℂ)*Flight.current (M.momentum z.1) e (signal M s u z) f‖ₑ^(2*n)
      ∂Flight.law m M.T)≤ENNReal.ofReal (pairPrice n (bound M) (payment M (M.momentum z.1))):=by
  apply normalized_current hm h o M.hd (ordered_torus_gap M.hd M.gap k)
    (signal_fixed M s u z) (one_signal M s u z) (pay_nn M _) (above M) (plenty M _) _ hn
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (reception M s u z)
    (L_pos _).le) (constant_nn _)).trans_eq
  unfold payment
  ring

end Visits
end Tower
end Model
end UV.OpticalMoment
