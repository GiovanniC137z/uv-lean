import UV.OpticalEndpointLegs

/-! No single marked off-diagonal hop needs an L¹ bound on a lone resolvent. Its trace has exactly one more hop in an ordered half of the slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

theorem past_ct (m T : ℝ) (v : Continuous V) (i j : Bool) (s : ℝ) :
    Continuous (fun t=>past m T V i j t s) :=
  continuous_iff_continuousAt.mpr fun t=>(past_d m T v i j s t).continuousAt

theorem future_ct (m T : ℝ) (v : Continuous V) (i j : Bool) (s : ℝ) :
    Continuous (fun t=>future m T V i j t s) :=
  continuous_iff_continuousAt.mpr fun t=>(future_d m T v i j s t).continuousAt

theorem extra_upper (hm : 0<m) (v : Continuous V) (hT : 0≤T) (s : ℝ) :
    green m T V false true s s =
      ∫ t in (0:ℝ)..s,decay (-m) s t * (V t * past m T V true true t s) := by
  have a:=incoming_step (F:=fun t=>past m T V false true t s) (G:=fun t=>V t*past m T V true true t s)
    (-m) 0 s s (past_d m T v false true s) (v.mul (past_ct m T v true true s))
  dsimp only at a
  rw [a,decay_same,one_mul,(boundary m T v true s).1,mul_zero,sub_zero,green,if_pos le_rfl]
  exact sub_eq_zero.mp ((jump hm v hT false true s).trans (if_neg Bool.false_ne_true))

theorem extra_lower (m T : ℝ) (v : Continuous V) (s : ℝ) :
    green m T V true false s s =
      -(∫ t in s..T,decay m s t * (conj (V t) * future m T V false false t s)) := by
  have a:=incoming_step (F:=fun t=>future m T V true false t s)
    (G:=fun t=>conj (V t)*future m T V false false t s) m s T s (future_d m T v true false s)
    ((link_ct v true).mul (future_ct m T v false false s))
  dsimp only at a
  rw [a,decay_same,one_mul,(boundary m T v false s).2,mul_zero,zero_sub,neg_neg,green,if_pos le_rfl]

theorem past_bound (hm : 0<m) (v : Continuous V) {s t : ℝ} (ht : 0≤t) (h : t≤s) (hs : s≤T)
    (i j : Bool) : ‖past m T V i j t s‖≤expense m V T := by
  have p : ‖incoming m V i t‖≤‖y m V t‖ := by
    cases i
    · exact (separation hm v ht).le
    · exact le_rfl
  have q : ‖outgoingDual m T V j s‖≤‖b m T V s‖ := by
    cases j
    · exact (separation hm (turn_ct T v) (sub_nonneg.mpr hs)).le
    · exact le_rfl
  rw [past,norm_div,norm_mul,norm_neg]
  exact (div_le_div_of_nonneg_right (mul_le_mul p q (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)).trans (entry_limit hm v ht h hs)

theorem future_bound (hm : 0<m) (v : Continuous V) {s t : ℝ} (hs : 0≤s) (h : s≤t) (ht : t≤T)
    (i j : Bool) : ‖future m T V i j t s‖≤expense m V T := by
  have p:= point_bound hm v ⟨hs,h.trans ht⟩ ⟨hs.trans h,ht⟩ i j
  rwa [green,if_pos h] at p

end Flow

end UV.OpticalMoment
