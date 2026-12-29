import UV.RelativisticFlightTowerProfile

/-! A common absolutely integrable pairing price for the two physical transverse polarizations and the measured Coulomb end. The spatial harmonic mode is held fixed. -/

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

def tail (a:ℝ) (p:S):=L p^(-(1+a))
def scalar (z:Photon):=(1+|z.2|)⁻¹/‖M.momentum z.1‖
def cover (a:ℝ) (z:Photon):=tail a (M.momentum z.1)*(√(M.lineT z)+scalar M z)

theorem tail_pos (a:ℝ) (p:S):0<tail a p:=Real.rpow_pos_of_pos (L_pos _) _
theorem scalar_nn (z:Photon):0≤scalar M z:=by unfold scalar;positivity
theorem roof_nn (a:ℝ) (z:Photon):0≤cover M a z:=
  mul_nonneg (tail_pos ..).le (add_nonneg (sqrt_nonneg _) (scalar_nn ..))

theorem roof_m (a:ℝ):Measurable (cover M a):=by
  have t:Measurable (fun z:Photon=>tail a (M.momentum z.1)):=
    (measurable_of_countable (fun k:Site=>tail a (M.momentum k))).comp measurable_fst
  have q:Measurable (scalar M):=
    (measurable_const.add measurable_snd.abs).inv.div (M.waveNumber measurable_id)
  exact t.mul ((M.lineT_m measurable_id).sqrt.add q)

theorem dominated {a b:ℝ} (h:a≤b) (z:Photon):cover M b z≤cover M a z:=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_L _)
    (neg_le_neg (add_le_add le_rfl h))) (add_nonneg (sqrt_nonneg _) (scalar_nn ..))

theorem charge_le (a:ℝ) (z:Photon):tail a (M.momentum z.1)*scalar M z≤cover M a z:=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) (tail_pos ..).le

theorem sky_le (a:ℝ) (z:Photon):tail a (M.momentum z.1)*√(M.lineT z)≤cover M a z:=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (scalar_nn ..)) (tail_pos ..).le

theorem discarded (a:ℝ) (t:ℝ):cover M a (0,t)=0:=by
  have h:M.momentum 0=0:=by ext i;simp [momentum,orderedTorusMomentum]
  simp [cover,lineT,scalar,h]

end Visits
end Tower
end Model
end UV.OpticalMoment
