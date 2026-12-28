import UV.ZeroKuboVacPolygon
import UV.ZeroKuboVacUniform

/-! Whole lifted segment with the value at the common basepoint removed. The estimate includes the displacement to the beginning of the segment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {R U : ℝ} {B : Background R} {n : ℕ}
  (hB : Control B U) (D : Walk n) (j : Fin n)

def beginStep (D : Walk n) (j : Fin n) := origin D j.val
def endStep (D : Walk n) (j : Fin n) := origin D (j.val+1)
def segment (D : Walk n) (j : Fin n) (r : ℝ) :=
  (beginStep D j).2 + r • (D j).2

def residual (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  ∫ r in (0:ℝ)..1,travel B (D j).2 (segment D j r) (endStep D j).1 z

def changeAt (B : Background R) (D : Walk n) (j : Fin n) (z : TwoBandPoint) :=
  drift B (beginStep D j).1 (endStep D j).1 (beginStep D j).2 z + residual B D j z

theorem step_length :
    |(D j).1| ≤ size D ∧ ‖(D j).2‖ ≤ size D := by
  have h := step_size D j
  unfold orderedHopLength at h
  constructor <;> linarith [norm_nonneg (D j).2,abs_nonneg (D j).1]

theorem before_length : ‖(beginStep D j).2‖ ≤ size D :=
  (le_add_of_nonneg_left (abs_nonneg _)).trans (origin_size D j.val j.isLt.le)

theorem after_length : |(endStep D j).1| ≤ size D :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (origin_size D (j.val+1) j.isLt)

theorem segment_length {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    |(endStep D j).1| + ‖segment D j r‖ ≤ 3*size D := by
  have h : ‖r • (D j).2‖ ≤ size D := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (step_length D j).2
  unfold segment
  linarith [after_length D j,before_length D j,norm_add_le (beginStep D j).2 (r • (D j).2)]

theorem along_cont (B : Background R) :
    Continuous (Function.uncurry fun z r =>
      travel B (D j).2 (segment D j r) (endStep D j).1 z) := by
  have hc := B.cf
  dsimp [Function.uncurry,travel,segment]
  fun_prop

theorem residual_cont (B : Background R) : Continuous (residual B D j) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (along_cont D j B) _ _

theorem change_cont (B : Background R) : Continuous (changeAt B D j) :=
  (drift_cont ..).add (residual_cont ..)

include hB
theorem residual_price :
    Budget (full R) (residual B D j) (3240*(size D ^4*U)) := by
  refine smooth_average _ (along_cont D j B) ?_
  intro r hr
  refine (hB.move ..).weaken ?_
  have hx := mul_le_mul (step_length D j).2 (segment_length D j hr)
    (by positivity) (size_nn D)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) hB.nn) (by norm_num : (0:ℝ)≤360))
  exact le_of_eq (by ring)

theorem change_price :
    Budget (full R) (changeAt B D j) (6488*(size D ^4*U)) := by
  have hv := hB.time (beginStep D j).1 (endStep D j).1 (beginStep D j).2
  have ht : |(endStep D j).1-(beginStep D j).1|≤size D := by
    rw [endStep,beginStep,origin_succ,Prod.fst_add,add_sub_cancel_left]
    exact (step_length D j).1
  have hm := mul_le_mul (before_length D j) ht (abs_nonneg _) (size_nn D)
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm 2) hB.nn
  apply (hv.add (residual_price hB D j) (drift_cont ..).measurable
    (residual_cont ..).measurable).weaken
  linarith only [hl]

end UV.SlabPhoton.Vacuum
