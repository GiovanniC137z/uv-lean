import UV.RelativisticFlightTowerHardScale

/-! Each contracted photon is integrable with no ultraviolet cutoff. Spatial sums are taken over the entire torus lattice. -/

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

theorem integrable_square {a:ℝ} (e:0<a):
    (∫⁻ z,ENNReal.ofReal (cover M a z^2) ∂photonLaw)<⊤:=by
  have d:((3:ℕ):ℝ)<3+2*a:=by push_cast;linarith
  have h:Summable (fun k:Site=>Grid.shell (3+2*a) (M.momentum k)):=by
    have r:= (Grid.clipped M.spacings (0:S) d).1
    simpa only [Grid.point,add_zero,momentum,orderedTorusMomentum] using r
  rw [photonLaw,lintegral_prod _ (by exact ((roof_m M a).pow_const _).ennreal_ofReal.aemeasurable),
    lintegral_count]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k=>row_price M a k) ?_
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg (rate_nn M)
    (Grid.shell_nn (3+2*a) (M.momentum k))) (h.mul_left _)]
  exact ENNReal.ofReal_lt_top

def packet (a:ℝ) (p:Packet) (z:Photon):=max (ENNReal.ofReal (cover M a z)) ‖p.f z‖ₑ
theorem packet_m (a:ℝ) (p:Packet):Measurable (packet M a p):=
  (roof_m M a).ennreal_ofReal.max p.m.enorm
theorem packet_finite {a:ℝ} (e:0<a) (p:Packet):
    (∫⁻ z,packet M a p z^2 ∂photonLaw)<⊤:=by
  have h (z:Photon):packet M a p z^2≤ENNReal.ofReal (cover M a z^2)+‖p.f z‖ₑ^2:=by
    rw [packet,ENNReal.ofReal_pow (roof_nn ..)]
    rcases max_choice (ENNReal.ofReal (cover M a z)) ‖p.f z‖ₑ with x|x
    · rw [x];exact le_add_right le_rfl
    rw [x];exact le_add_left le_rfl
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_add_left ((roof_m M a).pow_const _).ennreal_ofReal]
  exact ENNReal.add_lt_top.mpr ⟨integrable_square M e,p.paid.trans_lt (by simp)⟩

end Visits
end Tower
end Model
end UV.OpticalMoment
