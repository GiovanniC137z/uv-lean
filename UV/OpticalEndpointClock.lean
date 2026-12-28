import UV.OpticalEndpointPrepared
import UV.ContinueSeamClockLimit

/-! Reverse grid and its two true endpoints. The mesh tends to zero on the same dyadic sequence. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamAngular.mesh_zero UV.SeamAngular.node UV.SeamAngular.right_sum from UV.ContinueSeamClockLimit
variable {T : ℝ}
def tick (T : ℝ) (n : ℕ) := T/(2:ℝ)^n
def instant (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

theorem tick_pos (ht : 0<T) (n : ℕ) : 0<tick T n := div_pos ht (by positivity)
theorem tick_zero (T : ℝ) : Tendsto (tick T) atTop (𝓝 0) := UV.SeamAngular.mesh_zero T

theorem edge (T : ℝ) (n : ℕ) :
    instant T n 0=T ∧ instant T n (2^n)=0 := by
  unfold instant
  push_cast
  constructor
  · simp
  · field_simp <;> ring

def evaluate (T : ℝ) (f : ℝ→ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n),tick T n * f (instant T n (i+1))

theorem rotate_sum (g : ℕ→ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n,g (i+1))= (∑ i ∈ Finset.range n,g i)+(g n-g 0) := by
  have h := (Finset.sum_range_succ g n).symm.trans (Finset.sum_range_succ' g n)
  linarith only [h]

theorem quad_limit (ht : 0<T) {f : ℝ→ℝ} (cf : ContinuousOn f (Icc 0 T)) :
    Tendsto (evaluate T f) atTop (𝓝 (∫ v in (0:ℝ)..T,f v)) := by
  have a := UV.SeamAngular.right_sum ht cf
  have b := (tick_zero T).mul_const (f 0 - f T)
  rw [zero_mul] at b
  have z := a.add b
  rw [add_zero] at z
  apply z.congr
  intro n
  have h := rotate_sum (fun i => tick T n * f (instant T n i)) (2^n)
  rw [(edge T n).1,(edge T n).2,←mul_sub] at h
  exact h.symm

end UV.OpticalMoment
