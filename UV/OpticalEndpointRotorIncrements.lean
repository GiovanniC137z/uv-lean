import UV.OpticalEndpointCircleTime
import UV.OpticalEndpointModel
import UV.ContinueOSPositiveWick

/-! Disjoint clock intervals give the three independent Maxwell coordinates on one probability space. The zero-time increment vanishes identically. -/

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

abbrev Tick (T : ℝ) := Icc (0:ℝ) T
abbrev Event (T : ℝ) := Fin 3 × Tick T
def start (T : ℝ) (i : Fin 3) : ℝ := i.val*T

variable {T : ℝ}

def intervalMode (T : ℝ) (i : Fin 3) (t : ℝ) :=
  spot (3*T) (start T i+t)-spot (3*T) (start T i)

theorem start_nn (hT : 0<T) (i : Fin 3) : 0≤start T i := by
  unfold start
  positivity

theorem clock_slot (hT : 0<T) (i : Fin 3) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    start T i+t∈Icc (0:ℝ) (3*T) := by
  have k : (i.val:ℝ) ≤ 2:=by exact_mod_cast (show i.val ≤ 2 by omega)
  refine ⟨add_nonneg (start_nn hT i) ht.1,?_⟩
  unfold start
  linarith only [mul_le_mul_of_nonneg_right k hT.le,ht.2]

theorem clock_first (hT : 0<T) (i : Fin 3) : start T i∈Icc (0:ℝ) (3*T) := by
  simpa using clock_slot hT i (t:=0) ⟨le_rfl,hT.le⟩

theorem separate (hT : 0<T) {i j : Fin 3} (h : i<j) {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    start T i+s≤start T j := by
  have k : (i.val:ℝ)+1≤(j.val:ℝ):=by exact_mod_cast (show i.val+1≤j.val from h)
  unfold start
  linarith only [mul_le_mul_of_nonneg_right k hT.le,hs.2]

theorem interval_cross (hT : 0<T) {i j : Fin 3} {s t : ℝ}
    (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T) (h : i<j) :
    inner ℝ (intervalMode T i s) (intervalMode T j t)=0 := by
  have H : 0<3*T:=by positivity
  have u:=separate hT h hs
  have v:=(le_add_of_nonneg_right hs.1).trans u
  have w:=le_add_of_nonneg_right (a:=start T j) ht.1
  rw [intervalMode,intervalMode,inner_sub_left,inner_sub_right,inner_sub_right,
    spot_pair H (clock_slot hT i hs) (clock_slot hT j ht),
    spot_pair H (clock_slot hT i hs) (clock_first hT j),
    spot_pair H (clock_first hT i) (clock_slot hT j ht),
    spot_pair H (clock_first hT i) (clock_first hT j),
    min_eq_left (u.trans w),min_eq_left u,min_eq_left (v.trans w),min_eq_left v]
  ring

theorem interval_pair (hT : 0<T) (i j : Fin 3) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T) :
    inner ℝ (intervalMode T i s) (intervalMode T j t)=
      if i=j then 2*min s t else 0 := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [if_neg h.ne,interval_cross hT hs ht h]
  · have H : 0<3*T:=by positivity
    rw [if_pos rfl,intervalMode,intervalMode,inner_sub_left,inner_sub_right,inner_sub_right,
      spot_pair H (clock_slot hT i hs) (clock_slot hT i ht),
      spot_pair H (clock_slot hT i hs) (clock_first hT i),
      spot_pair H (clock_first hT i) (clock_slot hT i ht),
      spot_pair H (clock_first hT i) (clock_first hT i),
      min_add_add_left,min_eq_right (le_add_of_nonneg_right hs.1),
      min_eq_left (le_add_of_nonneg_right ht.1),min_self]
    ring
  · rw [if_neg h.ne',real_inner_comm,interval_cross hT ht hs h]

end Rotor

end UV.OpticalMoment
