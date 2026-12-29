import UV.RelativisticFlightTowerRoof

/-! Sharp integration in the real temporal frequency before the three-dimensional momentum sum. Both terms omit the harmonic mode. -/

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

theorem squares (a:ℝ) (k:Site) (x:ℝ):
    ENNReal.ofReal (cover M a (k,x)^2)≤
      ENNReal.ofReal (2*tail a (M.momentum k)^2)*
      (ENNReal.ofReal (orderedTorusTransverse M.δ 0 k x)+
       ENNReal.ofReal (orderedTorusCoulomb M.δ 0 k x)):=by
  by_cases e:k=0
  · subst k;rw [discarded,zero_pow (by decide),ENNReal.ofReal_zero];exact bot_le
  have t:M.lineT (k,x)=orderedTorusTransverse M.δ 0 k x:=by
    simp [lineT,e,orderedTorusTransverse,momentum]
  have b:scalar M (k,x)^2=orderedTorusCoulomb M.δ 0 k x:=by
    simp [scalar,mul_pow,orderedTorusCoulomb,momentum,e,div_eq_mul_inv,mul_comm]
  rw [←t,←b,←ENNReal.ofReal_add (M.lineT_nn _) (sq_nonneg _),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [cover,mul_pow,mul_assoc,mul_left_comm]
  have h:=sq_nonneg (√(M.lineT (k,x))-scalar M (k,x))
  rw [sub_sq,sq_sqrt (M.lineT_nn _)] at h
  rw [add_sq,sq_sqrt (M.lineT_nn _)]
  nlinarith only [mul_nonneg (sq_nonneg (tail a (M.momentum k))) h]

theorem time_row (a:ℝ) (k:Site) (e:k≠0):
    (∫⁻ x:ℝ,ENNReal.ofReal (cover M a (k,x)^2))≤
      ENNReal.ofReal (2*tail a (M.momentum k)^2)*
      (ENNReal.ofReal (π/‖M.momentum k‖)+ENNReal.ofReal (2/‖M.momentum k‖^2)):=by
  obtain ⟨u,v⟩:=ordered_torus_photon_time M.hd M.gap 0 k
  refine (lintegral_mono (squares M a k)).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left,
    u,v,if_neg e,if_neg e]
  · simp [momentum,div_eq_mul_inv,ENNReal.ofReal_mul pi_pos.le,ENNReal.ofReal_mul
      (by norm_num : (0:ℝ)≤2)]
  simp only [orderedTorusTransverse,if_neg e]
  fun_prop

end Visits
end Tower
end Model
end UV.OpticalMoment
