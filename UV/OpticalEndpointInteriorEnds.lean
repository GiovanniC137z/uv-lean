import UV.OpticalEndpointInteriorSupport
import UV.OpticalEndpointOrderedResult
import UV.OpticalEndpointNormalization

/-! The exact neutral slab measure retains the ground energy factor. Taking moduli also admits complex tests. -/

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
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


def ends (v w : RadialL2) (p : M.Path) := ENNReal.ofReal ‖M.external v w 0 p‖

def neutralSlab (v w : RadialL2) := M.law.withDensity (M.ends v w)

theorem ends_m (v w : RadialL2) : Measurable (M.ends v w) :=
  (M.external_m _ _ _).norm.ennreal_ofReal

theorem ends_read (v w : RadialL2) (p : M.Path) :
    ‖M.external v w 0 p‖=exp (-(energy*M.T))*(ratio v (p.val 0)*ratio w (p.val M.T)) := by
  rw [external,norm_mul,norm_mul,Complex.norm_conj,read_norm,read_norm,Complex.norm_real,
    Real.norm_of_nonneg (M.angular_bound 0 p).1.le]
  simp only [angular,Int.cast_zero,zero_pow (by norm_num:2≠0),zero_mul,add_zero]
  ring

theorem ends_live {v w : RadialL2} (hv : v≠0) (hw : w≠0) :
    0<M.neutralSlab v w univ := by
  rw [neutralSlab,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  refine pos_of_ne_zero fun h => InteriorHeat.pair_nonzero M.ht hv hw ?_
  filter_upwards [(lintegral_eq_zero_iff (M.ends_m v w)).mp h] with p hp
  have z : ‖M.external v w 0 p‖=0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (norm_nonneg _)
  rw [M.ends_read] at z
  exact (mul_eq_zero.mp z).resolve_left (exp_pos _).ne'

theorem neutral_price (P : Power) (C : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : RadialL2,
      (∫⁻ p,ENNReal.ofReal (exp (C*M.B p))*M.pay P p ∂M.neutralSlab v w) ≤
        ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨D,h,b⟩ := M.reserve P C
  refine ⟨D,h,fun v w => ?_⟩
  rw [neutralSlab,lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (M.ends_m v w) (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  refine le_trans (lintegral_mono fun p=>?_) (b v w)
  rw [Pi.mul_apply,←mul_assoc,ends,←ENNReal.ofReal_mul (norm_nonneg _)]
  refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
  exact (mul_le_mul_of_nonneg_right (M.external_bound v w 0 p) (exp_nonneg _)).trans_eq
    (by unfold major;ring)

end Model

end UV.OpticalMoment
