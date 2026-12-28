import UV.OpticalEndpointSubcritical

/-! The four optical occupation terms. The determinant exponent controls the anchor, the split and ordinary hop times under both scalar and spinor hypotheses. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair

structure Exponents where
  b : ℕ
  slots : b=0 ∨ b=1
  α : ℝ
  γ : ℝ
  ha : 0<α
  hg : 0<γ
  close : γ ≤ α/2
  sub : (3+2*(b:ℝ))*α/2<2

namespace Exponents

variable (E : Exponents)

def detPower := (3+2*(E.b:ℝ))*E.α/2
def plain := (E.b:ℝ)*E.α/2
def anchor := (3+(E.b:ℝ))*E.α/2

theorem powers :
    E.γ<2 ∧ (E.b:ℝ)*E.α<2 ∧ E.anchor≤E.detPower ∧ E.plain≤E.detPower ∧
    0≤E.plain ∧ 0≤E.detPower := by
  have hp : 0≤(E.b:ℝ)*E.α := mul_nonneg (by positivity) E.ha.le
  unfold anchor plain detPower
  have z:=E.sub
  have a:=E.ha
  have g:=E.close
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def cost := plus (plus (power (show (0:ℝ)<2 by norm_num)) (power E.sub))
  (plus (power E.powers.2.1) (power E.powers.1))

theorem formula {r : ℝ} (hr : 0<r) :
    E.cost.V r = 1+r^(-E.detPower)+r^(-((E.b:ℝ)*E.α))+r^(-E.γ) := by
  simp only [cost,plus,power,inverse,abs_of_pos hr,neg_zero,rpow_zero,detPower,add_assoc]

theorem dominates {r s : ℝ} (hr : 0<r) (hu : r≤1) (hs : s≤E.detPower) :
    1+r^(-s) ≤ E.cost.V r := by
  rw [formula E hr]
  have a := Real.rpow_le_rpow_of_exponent_ge hr hu (neg_le_neg hs)
  exact (add_le_add le_rfl a).trans
    ((le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))

theorem optical {r : ℝ} (hr : 0<r) (hu : r≤1) :
    r^(E.α/2)≤r^E.γ := rpow_le_rpow_of_exponent_ge hr hu E.close

def scalar : Exponents := ⟨0,.inl rfl,1,1/2,by norm_num,by norm_num,le_rfl,by norm_num⟩
def spinor : Exponents := ⟨1,.inr rfl,2/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

end Exponents

end UV.OpticalMoment
