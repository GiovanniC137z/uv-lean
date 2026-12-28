import UV.OpticalEndpointSew

/-! The two one-sided Green values implement the onsite reference, with the upper slot propagated from the left and the lower slot from the right. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m T : ℝ) (V : ℝ→ℂ)

def incoming (i : Bool) (s : ℝ) := if i then y m V s else x m V s
def outgoing (i : Bool) (s : ℝ) := if i then -a m T V s else b m T V s
def incomingDual (j : Bool) (s : ℝ) := if j then -x m V s else y m V s
def outgoingDual (j : Bool) (s : ℝ) := if j then b m T V s else a m T V s

def past (i j : Bool) (t s : ℝ) := -incoming m V i t * outgoingDual m T V j s / y m V T
def future (i j : Bool) (t s : ℝ) := outgoing m T V i t * incomingDual m V j s / y m V T

def green (i j : Bool) (t s : ℝ) :=
  if s≤t then future m T V i j t s else past m T V i j t s

variable {m T V} {s t : ℝ}

theorem jump (hm : 0<m) (v : Continuous V) (hT : 0≤T) (i j : Bool) (t : ℝ) :
    future m T V i j t t - past m T V i j t t = if i=j then 1 else 0 := by
  unfold future past
  rw [←sub_div,div_eq_iff (W_ne hm v hT)]
  have w := constant_w m T v t
  unfold wronskian at w
  cases i <;> cases j <;>
    simp [outgoing,incoming,outgoingDual,incomingDual,←w] <;> ring

theorem boundary (m T : ℝ) (v : Continuous V) (j : Bool) (s : ℝ) :
    past m T V false j 0 s=0 ∧ future m T V true j T s=0 := by
  simp [past,future,incoming,outgoing,a,x_zero _ v,x_zero _ (turn_ct T v)]

theorem point_bound (hm : 0<m) (v : Continuous V) (hs : s∈Icc (0:ℝ) T)
    (ht : t∈Icc (0:ℝ) T) (i j : Bool) :
    ‖green m T V i j t s‖≤expense m V T := by
  have in1 (z : ℝ) (p : 0≤z) : ‖incoming m V i z‖≤‖y m V z‖ := by
    cases i
    · exact (separation hm v p).le
    · exact le_rfl
  have in2 (z : ℝ) (p : 0≤z) : ‖incomingDual m V j z‖≤‖y m V z‖ := by
    cases j
    · exact le_rfl
    · simpa [incomingDual] using (separation hm v p).le
  have out1 (z : ℝ) (p : z≤T) : ‖outgoing m T V i z‖≤‖b m T V z‖ := by
    cases i
    · exact le_rfl
    · simpa [outgoing,a,b] using (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
  have out2 (z : ℝ) (p : z≤T) : ‖outgoingDual m T V j z‖≤‖b m T V z‖ := by
    cases j
    · exact (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
    · exact le_rfl
  unfold green
  split
  next h =>
    rw [future,norm_div,norm_mul,mul_comm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in2 _ hs.1) (out1 _ ht.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v hs.1 h ht.2)
  next h =>
    rw [past,norm_div,norm_mul,norm_neg]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in1 _ ht.1) (out2 _ hs.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v ht.1 (le_of_not_ge h) hs.2)

end Flow

end UV.OpticalMoment
