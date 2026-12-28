import UV.OpticalEndpointHopDuhamel

/-! The inverse computed from the two fundamental solutions satisfies the onsite resolvent identity, including both diagonal traces and the boundary value conventions. -/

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
open Flow
variable {V:ℝ→ℂ}


theorem direct_left (j:Bool) (s t:ℝ) :
    M.direct j s false t=
      if s≤t then Flow.decay (-M.m) t s*(if false=j then 1 else 0) else 0 := by
  by_cases a:s=t
  · subst t
    simp [direct,decay_same]
  cases j <;> simp [direct,bareSlot_explicit,Flow.decay,a,le_iff_lt_or_eq]

theorem direct_right (j:Bool) (s t:ℝ) :
    M.direct j s true t=
      if s≤t then 0 else -(Flow.decay M.m t s*(if true=j then 1 else 0)) := by
  by_cases h:s≤t
  · simp [direct,bareSlot_explicit,h,not_lt.mpr h]
  cases j <;> simp [direct,bareSlot_explicit,Flow.decay,h,lt_of_not_ge h]

theorem resolvent (v:Continuous V) (j:Bool) {s:ℝ} (hs:s∈Icc 0 M.T)
    (i:Bool) {t:ℝ} (ht:t∈Icc 0 M.T) :
    M.exactColumn V j s i t =
      M.direct j s i t+M.extend V (M.exactColumn V j s) i t := by
  obtain ⟨a,b⟩:=Flow.boundary M.m M.T v j s
  cases i
  · rw [M.direct_left,M.extend_left V j ht,exactColumn,Flow.green]
    by_cases h:s≤t
    · rw [if_pos h,if_pos h,feed_jump M.hm M.ht.le v false j s t hs.1 h,a,
        Flow.decay_same]
      simp only [Flow.rate,if_false,Bool.false_eq_true]
      ring
    rw [if_neg h,if_neg h,(feed_left M.m M.T v false j s t ht.1 (le_of_not_ge h)).2,
      a,Flow.decay_same,one_mul,mul_zero,sub_zero,zero_add]
  rw [M.direct_right,M.extend_right V j ht,exactColumn,Flow.green]
  by_cases h:s≤t
  · rw [if_pos h,if_pos h,(feed_right M.m M.T v true j s t ht.2 h).2,
      b,Flow.decay_same,one_mul,mul_zero,zero_sub,neg_neg,zero_add]
  rw [if_neg h,if_neg h,feed_jump M.hm M.ht.le v true j s t (le_of_not_ge h) hs.2,b,
    Flow.decay_same]
  simp only [Flow.rate,if_true]
  ring

theorem direct_ae (j:Bool) (s:ℝ) :
    ∀ᵐ t ∂M.slab,∀ i:Bool,M.direct j s i t=(if i=j then M.bareSlot i t s else 0) := by
  have h:∀ᵐ t:ℝ, t≠s:=by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae (s:=Ioc 0 M.T) h] with t ht i
  simp [direct,Ne.symm ht]

end Model

end UV.OpticalMoment
