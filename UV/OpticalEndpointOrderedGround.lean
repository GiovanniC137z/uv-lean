import UV.OpticalEndpointOrderedState

/-! The stationary charged preparation pays the entire path cost with arbitrary polynomial factors via its exact centrifugal weight. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

theorem charge_payment (P:Power) (A:ℝ) :
    (∫⁻ p,ENNReal.ofReal (exp (A*M.B p))*M.pay P p ∂f.charged M.ht)<⊤ := by
  rw [Profile.charged,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (f.density_m M.ht).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have jj:0<(j.val:ℝ)^2:=sq_pos_of_ne_zero (by exact_mod_cast j.property)
  have z:=M.control_two jj A 0 P.n
  have i:=(z.integrable (by norm_num)).const_mul (exp (M.T*(a.e-energy))*f.C^2*P.c)
  have fi:=i.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at fi
  refine lt_of_le_of_lt (lintegral_mono fun p=>?_) fi
  have d:=P.nn
  have e:=M.control_nn A 0 ((j.val:ℝ)^2) P.n p
  rw [Pi.mul_apply,pay,←ENNReal.ofReal_mul (exp_nonneg _),
    ←ENNReal.ofReal_mul (f.density_nn M.ht p),Real.norm_of_nonneg (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have u:f.f (p.val 0)*f.f (p.val M.T)≤f.C^2:=by
    rw [sq]
    exact mul_le_mul (f.cap _).2 (f.cap _).2 (f.cap _).1 ((f.cap 0).1.trans (f.cap 0).2)
  have he:M.control A 0 ((j.val:ℝ)^2) P.n p=
      M.size p^P.n*(exp (-Hopping.penalty j p)*exp (A*M.B p)):=by
    rw [control,ledger,zero_mul,add_zero,←exp_add,sub_eq_add_neg,add_comm]
    rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (exp_nonneg _)) d) e)
  rw [he,Profile.density,Profile.endWeight,Profile.incoming,price]
  exact le_of_eq (by ring)

def groundSlab : M.SlabState where
  ρ:=f.charged M.ht
  live:=by rw [measure_univ]; exact zero_lt_one
  wall:=M.charged_wall f
  paid:=M.charge_payment f

end Model

end UV.OpticalMoment
