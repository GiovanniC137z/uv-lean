import UV.OpticalEndpointHopResult

/-! The two directed onsite slots on the slab, with strict inequalities at the jump. The exponential majorant counts both orientations and uses the same mass. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


def timeSlots : Model false where
  E := Exponents.moving 0 (.inl rfl)
  m:=M.m
  g:=M.g
  T:=M.T
  κ:=M.κ
  a:=M.a
  δ:=M.δ
  d:=M.d
  hm:=M.hm
  ht:=M.ht
  hk:=M.hk
  ha:=M.ha
  hd:=M.hd
  gap:=M.gap

abbrev directSlot (i:Bool) := M.timeSlots.bareSlot i
abbrev duration := M.timeSlots.bareDecay

theorem reverse_slot (i:Bool) (t s:ℝ) :
    M.directSlot (!i) s t= -conj (M.directSlot i t s) := by
  cases i <;> simp only [directSlot,bareSlot_explicit,Bool.not_true,Bool.not_false,
    if_true,Bool.false_eq_true,if_false] <;>
    split <;> simp only [map_neg,map_zero,Complex.conj_ofReal,neg_zero,neg_neg] <;>
      simp only [show M.timeSlots.m*(s-t)= -M.timeSlots.m*(t-s) by ring,
        show -M.timeSlots.m*(s-t)= M.timeSlots.m*(t-s) by ring]

theorem duration_budget (s:ℝ) : (∫ t,M.duration t s ∂M.slab)≤2/M.m := by
  have p:=M.hm
  have w:=M.timeSlots.bareDecay_int s
  have h:Integrable (fun t=>M.duration t s) M.slab :=
    Integrable.of_bound (by unfold duration bareDecay;fun_prop) 1 (ae_of_all _ fun t=>by
      rw [Real.norm_of_nonneg (M.timeSlots.bareDecay_range t s).1.le]
      exact (M.timeSlots.bareDecay_range t s).2)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤2/M.m)).mp
  rw [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun t=>(M.timeSlots.bareDecay_range t s).1.le)]
  exact w

def contraction := 2*|M.g|/M.m
theorem contraction_nn : 0≤M.contraction :=
  div_nonneg (by positivity) M.hm.le
theorem contraction_lt (small:2*|M.g|<M.m) : M.contraction<1 :=
  (div_lt_one M.hm).mpr small

end Model

end UV.OpticalMoment
