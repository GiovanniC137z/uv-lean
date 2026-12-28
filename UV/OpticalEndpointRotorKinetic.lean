import UV.OpticalEndpointRotorCell
import UV.OpticalEndpointCircleSeveral

/-! The Maxwell heat multiplier, including its factor of one half, from the lifted coordinate rather than an independent kinetic postulate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor
open CircleClock ProbabilityTheory

variable {T V₀ s t : ℝ}

def incMode (T L V₀ e s t : ℝ) (i : Fin 3) :=
  (e*L/sqrt V₀) • (feature T i t-feature T i s)

theorem inc_pair (hT : 0<T) (L : ℝ) (hV : 0<V₀) (e : ℝ)
    (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T) (a : s≤t) (i j : Fin 3) :
    inner ℝ (incMode T L V₀ e s t i) (incMode T L V₀ e s t j)=
      if i=j then e^2*L^2/V₀*(t-s) else 0 := by
  rw [incMode,incMode,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,
    div_pow,mul_pow,sq_sqrt hV.le,inner_sub_left,inner_sub_right,inner_sub_right,
    feature_pair hT i j ht ht,feature_pair hT i j ht hs,feature_pair hT i j hs ht,
    feature_pair hT i j hs hs,min_self,min_self,min_eq_left a,min_eq_right a]
  split <;> ring

theorem lift_read (T L V₀ e s t : ℝ) (x : Cell) (i : Fin 3) :
    ∀ᵐ z ∂noise,lifted T L V₀ e x z t i-lifted T L V₀ e x z s i=z (incMode T L V₀ e s t i) := by
  let a:=e*L/sqrt V₀
  filter_upwards [observe_motion T i t,observe_motion T i s,
    linear_two a (-a) (feature T i t) (feature T i s)] with z b c h
  change angleAt x i+a*motion T z i t-(angleAt x i+a*motion T z i s)=
    z (a • (feature T i t-feature T i s))
  rw [b,c,smul_sub,sub_eq_add_neg (a • feature T i t),←neg_smul,h]
  ring

def eigen (L V₀ e : ℝ) (j : Fin 3→ℤ) :=
  e^2*L^2/(2*V₀)*(∑ i,(j i:ℝ)^2)
theorem eigen_nn (L : ℝ) (hV : 0<V₀) (e : ℝ) (j : Fin 3→ℤ) :
    0≤eigen L V₀ e j := by unfold eigen; positivity

theorem rotor_heat (hT : 0<T) (L : ℝ) (hV : 0<V₀) (e : ℝ) (x : Cell)
    (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T) (a : s≤t) (j : Fin 3→ℤ) :
    (∫ z,∏ i,omegaPhase ((j i:ℝ)*(lifted T L V₀ e x z t i-lifted T L V₀ e x z s i)) ∂noise)=
      (exp (-(eigen L V₀ e j*(t-s))):ℂ) := by
  let f:=incMode T L V₀ e s t
  have k (i r : Fin 3) := inc_pair hT L hV e hs ht a i r
  have u (i r) (w : i≠r) : inner ℝ (f i) (f r)=0:=by rw [k,if_neg w]
  have v (i) : ‖f i‖^2=e^2*L^2/V₀*(t-s):=by rw [←real_inner_self_eq_norm_sq,k,if_pos rfl]
  refine Eq.trans ?_ ((gaussian_word f j).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (lift_read T L V₀ e s t x)] with z b
    apply Finset.prod_congr rfl
    intro i _
    rw [b i,real_character]
    rfl
  rw [chainNorm f j u]
  simp only [v,←Finset.sum_mul,eigen]
  ring_nf

end Rotor

end UV.OpticalMoment
