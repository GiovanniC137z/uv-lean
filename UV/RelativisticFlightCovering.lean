import UV.RelativisticFlightSpectrum

/-! Common controls on the cut heat factor, the lifted horizontal segment and the occupation primitive. No essential supremum over random flight paths is taken. -/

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
variable (P:M.Path) (hp:M.inside P) (w:Gap.envelope P≠⊤)

theorem flightRoof_covers {t:ℝ} (a:t∈Icc 0 M.T) (z:Photon):
    M.trans (P.val t) z≤M.flightRoof P hp w z ∧
    M.sky P z≤M.flightRoof P hp w z ∧
    L (M.momentum z.1)*M.coulomb P t z≤M.flightRoof P hp w z:=by
  have e (x:ℝ) (d:0≤x) (l:x≤M.travelLimit P z) (c:ENNReal.ofReal (x^2)≤M.travelMass P hp w z) :
      x≤M.flightRoof P hp w z:=by
    have r:=(min_le_right (M.travelMass P hp w z)
      (ENNReal.ofReal (M.travelLimit P z^2))).trans_lt ENNReal.ofReal_lt_top
    apply le_of_sq_le_sq _ (M.flightRoof_nn P hp w z)
    rw [flightRoof,Real.sq_sqrt ENNReal.toReal_nonneg,
      ←ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,ENNReal.ofReal_toReal r.ne]
    exact le_min c (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ d l 2))
  obtain ⟨x,y,_⟩:=M.localLimit_caps 1 P hp a z
  have h:=M.sky_nn P z
  have k:=L_pos (M.momentum z.1)
  have l:0≤M.localLimit 1 z:=(M.trans_nn _ _).trans x
  have f:L (M.momentum z.1)*M.localLimit 1 z≤M.travelLimit P z:=le_add_of_nonneg_right h
  refine ⟨e _ (M.trans_nn ..) (x.trans ((le_mul_of_one_le_left l
      (show 1≤L (M.momentum z.1) from le_add_of_nonneg_right (norm_nonneg _))).trans f))
    (((M.depth_cover P hp (M.level_ge P) a z).trans (le_add_right le_rfl)).trans
      (le_add_right le_rfl)),
    e _ h (le_add_of_nonneg_left (mul_nonneg k.le l)) (((M.sky_bound P z).trans
      (le_add_left le_rfl)).trans (le_add_right le_rfl)),
    e _ (mul_nonneg k.le (M.coulomb_nn ..)) ((mul_le_mul_of_nonneg_left y k.le).trans f) ?_⟩
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  exact (mul_le_mul' le_rfl (M.deep_bound P hp w (5*M.levelCount P) z a)).trans
    (le_add_left le_rfl)

end Model

end UV.OpticalMoment
