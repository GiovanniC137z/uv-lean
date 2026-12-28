import UV.OpticalEndpointPrepared

/-! Uniform dyadic quadrature on the finite slab. The Markov chain indexes the path from the terminal time backwards. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {T : ℝ}
def tick (T : ℝ) (n : ℕ) := T/(2:ℝ)^n
def instant (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

theorem tick_pos (ht : 0<T) (n : ℕ) : 0<tick T n := div_pos ht (by positivity)
theorem tick_zero (T : ℝ) : Tendsto (tick T) atTop (𝓝 0) := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(2:ℝ)⁻¹)
    (by norm_num) (by norm_num)).const_mul T
  simpa only [tick,inv_pow,mul_zero,div_eq_mul_inv] using t

theorem edge (T : ℝ) (n : ℕ) :
    instant T n 0=T ∧ instant T n (2^n)=0 := by
  unfold instant
  push_cast
  constructor
  · simp
  · field_simp <;> ring

theorem spacing (T : ℝ) (n i : ℕ) :
    instant T n i-instant T n (i+1)=tick T n := by
  unfold instant tick
  push_cast
  ring

theorem cell (ht : 0<T) (n : ℕ) {i : ℕ} (hi : i<2^n) :
    instant T n (i+1) ≤ instant T n i ∧
      Icc (instant T n (i+1)) (instant T n i) ⊆ Icc 0 T := by
  have p := tick_pos ht n
  refine ⟨sub_nonneg.mp ((spacing T n i).symm ▸ p.le),Icc_subset_Icc ?_ ?_⟩
  · rw [instant,sub_nonneg,div_le_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact_mod_cast Nat.succ_le_of_lt hi
  · rw [instant]
    exact sub_le_self _ (by positivity)

def evaluate (T : ℝ) (f : ℝ→ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n),tick T n * f (instant T n (i+1))

theorem split_integral (ht : 0<T) {f : ℝ→ℝ} (cf : ContinuousOn f (Icc 0 T)) (n : ℕ) :
    (∫ v in (0:ℝ)..T,f v)=∑ i ∈ Finset.range (2^n),
      ∫ v in instant T n (i+1)..instant T n i,f v := by
  have s (i) (hi : i<2^n) : IntervalIntegrable f volume (instant T n i) (instant T n (i+1)) := by
    obtain ⟨a,b⟩ := cell ht n hi
    exact ((cf.mono b).intervalIntegrable_of_Icc a).symm
  have h := intervalIntegral.sum_integral_adjacent_intervals (a:=instant T n) s
  rw [(edge T n).1,(edge T n).2] at h
  rw [intervalIntegral.integral_symm,←h,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_symm ..).symm

end UV.OpticalMoment
