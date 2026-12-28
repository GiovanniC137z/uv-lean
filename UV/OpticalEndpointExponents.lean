import UV.OpticalEndpointSubcritical

/-! The four occupation terms. The default index is the calibrated optical family. The other index is the exact moving model with both exponents one. Only the optical branch has an integrable neutral form cost. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair

structure Exponents (opticalFamily : Bool := true) where
  b : ℕ
  slots : b=0 ∨ b=1
  α : ℝ
  γ : ℝ
  ha : 0<α
  hg : 0<γ
  close : if opticalFamily then γ ≤ α/2 else γ=1
  sub : if opticalFamily then (3+2*(b:ℝ))*α/2<2 else α=1

namespace Exponents

variable {cal : Bool} (E : Exponents cal)

def detPower := (3+2*(E.b:ℝ))*E.α/2
def plain := (E.b:ℝ)*E.α/2
def anchor := (3+(E.b:ℝ))*E.α/2

theorem powers :
    E.γ<2 ∧ (E.b:ℝ)*E.α<2 ∧ E.anchor≤E.detPower ∧ E.plain≤E.detPower ∧
    0≤E.plain ∧ 0≤E.detPower := by
  have hp : 0≤(E.b:ℝ)*E.α := mul_nonneg (by positivity) E.ha.le
  unfold anchor plain detPower
  have a:=E.ha
  cases cal with
  | true =>
    have z:(3+2*(E.b:ℝ))*E.α/2<2:=E.sub
    have g:E.γ≤E.α/2:=E.close
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  | false =>
    have z:E.α=1:=E.sub
    have g:E.γ=1:=E.close
    rcases E.slots with b|b <;> norm_num [b,z,g]

def cost (E : Exponents) := plus (plus (power (show (0:ℝ)<2 by norm_num)) (power (show (3+2*(E.b:ℝ))*E.α/2<2 from E.sub)))
  (plus (power E.powers.2.1) (power E.powers.1))

theorem formula (E : Exponents) {r : ℝ} (hr : 0<r) :
    E.cost.V r = 1+r^(-E.detPower)+r^(-((E.b:ℝ)*E.α))+r^(-E.γ) := by
  simp only [cost,plus,power,inverse,abs_of_pos hr,neg_zero,rpow_zero,detPower,add_assoc]

def rate (r:ℝ) := (inverse 0 r+inverse E.detPower r)+
  (inverse ((E.b:ℝ)*E.α) r+inverse E.γ r)

theorem rate_nn (r:ℝ) : 0≤E.rate r :=
  add_nonneg (add_nonneg (inverse_nn _ _) (inverse_nn _ _))
    (add_nonneg (inverse_nn _ _) (inverse_nn _ _))
theorem rate_m : Measurable E.rate := by unfold rate inverse;fun_prop
theorem rate_c {T:ℝ} (p:RadialHistory T) :
    ContinuousOn (fun t=>E.rate (p.val t)) (Icc 0 T) :=
  (((inverse_ct _).add (inverse_ct _)).add ((inverse_ct _).add (inverse_ct _))).comp
    p.val.continuous.continuousOn p.property
theorem rate_formula {r : ℝ} (hr : 0<r) :
    E.rate r = 1+r^(-E.detPower)+r^(-((E.b:ℝ)*E.α))+r^(-E.γ) := by
  simp only [rate,inverse,abs_of_pos hr,neg_zero,rpow_zero,add_assoc]

theorem dominates {r s : ℝ} (hr : 0<r) (hu : r≤1) (hs : s≤E.detPower) :
    1+r^(-s) ≤ E.rate r := by
  rw [rate_formula E hr]
  have a := Real.rpow_le_rpow_of_exponent_ge hr hu (neg_le_neg hs)
  exact (add_le_add le_rfl a).trans
    ((le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))

theorem optical (E : Exponents) {r : ℝ} (hr : 0<r) (hu : r≤1) :
    r^(E.α/2)≤r^E.γ := rpow_le_rpow_of_exponent_ge hr hu E.close

def moving (b : ℕ) (hb : b=0 ∨ b=1) : Exponents false :=
  ⟨b,hb,1,1,zero_lt_one,zero_lt_one,by simp,by simp⟩

def scalar : Exponents := ⟨0,.inl rfl,1,1/2,by norm_num,by norm_num,le_rfl,by norm_num⟩
def spinor : Exponents := ⟨1,.inr rfl,2/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

end Exponents

end UV.OpticalMoment
