import UV.OpticalEndpointHopCoulomb
import UV.OpticalEndpointClosed

/-! The horizontal readout can be bounded at the path minimum after dropping the pulse. The worst spatial charge is cubic in the reciprocal minimum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model false)
open Hopping
open Gap

def spaceCover (p:M.Path) (z:Photon) :=
  ENNReal.ofReal (M.trans (least p) z^2*peak p)

theorem spaceCover_m (p:M.Path) : Measurable (M.spaceCover p) := by
  obtain ⟨r,_,h,_⟩:=least_attained M.ht p
  have m:Measurable (M.trans (least p)):=by
    rw [h]
    exact M.trans_m (p:=fun _=>p) (s:=fun _=>r)
      measurable_const measurable_const measurable_id
  exact ((m.pow_const (2:ℕ)).mul_const _).ennreal_ofReal

theorem uniform_space {p:M.Path} (hi:M.inside p) (z:Photon)
    {t:ℝ} (a:t∈Icc 0 M.T) :
    ENNReal.ofReal (M.trans (p.val t) z^2)≤M.spaceCover p z := by
  have b:=least_pos M.ht p
  have r:=p.property t a
  have s:=M.moving_readout b
  have d:exp (-(M.width (p.val t)*‖M.momentum z.1‖)) ≤
      exp (-(M.width (least p)*‖M.momentum z.1‖)) := by
    rw [exp_le_exp,neg_le_neg_iff,(M.moving_readout r).2,s.2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M.bottom p a)
      M.ha.le) (norm_nonneg _)
  have e:=pow_le_pow_left₀ (exp_nonneg _) d 2
  apply ENNReal.ofReal_le_ofReal
  rw [trans,trans,mul_pow,mul_pow,mul_pow,mul_pow,s.1,(M.moving_readout r).1,
    peak,mul_right_comm _ ((Real.sqrt _) ^ 2),mul_right_comm (least p),
    mul_inv_cancel₀ b.ne',one_mul]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (sq_nonneg _)
    (hi _ a)).trans e) (sq_nonneg _)

def spaceCharge (p:M.Path) := M.AT*peak p^3

theorem spaceCharge_nn (p:M.Path) : 0≤M.spaceCharge p :=
  mul_nonneg M.AT_pos.le (pow_nonneg (peak_pos M.ht p).le 3)

theorem uniform_transverse {p:M.Path} (hi:M.inside p) :
    (∫⁻ z,M.spaceCover p z ∂photonLaw)≤ENNReal.ofReal (M.spaceCharge p) := by
  obtain ⟨r,hr,h,_⟩:=least_attained M.ht p
  have b:=least_pos M.ht p
  have m:Measurable (M.trans (least p)):=by
    rw [h]
    exact M.trans_m (p:=fun _=>p) (s:=fun _=>r)
      measurable_const measurable_const measurable_id
  simp only [spaceCover,ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ (m.pow_const (2:ℕ)).ennreal_ofReal]
  refine (mul_le_mul' (M.transverse (least p) ⟨b,h.trans_le (hi r hr)⟩) le_rfl).trans_eq ?_
  have c:=M.AT_pos
  simp only [transPrice,if_false,Bool.false_eq_true]
  rw [←ENNReal.ofReal_mul (by positivity),spaceCharge,pow_succ _ 2,←mul_assoc]
  rfl

end Model

end UV.OpticalMoment
