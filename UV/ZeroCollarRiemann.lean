import UV.ZeroCollarTop

/-! The monotone radial density is squeezed by endpoint sums with a uniform one-cell error. The argument does not differentiate the singular potential. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x t : ℝ} {n : ℕ}

def simpleTrace (x t : ℝ) := free t * ∫ r in (0:ℝ)..1,density x t r

theorem density_bounds (hx : 0≤x) (ht : 0≤t) (r : ℝ) :
    0≤density x t r ∧ density x t r≤1 := by
  unfold density
  split
  · exact ⟨exp_nonneg _,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (wall_nn hx _))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem density_mono (hx : 0≤x) (ht : 0≤t) : Monotone (density x t) := by
  intro r s hrs
  by_cases h : 0<r
  · simp only [density,if_pos h,if_pos (h.trans_le hrs)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (wall_le hx h hrs) (neg_nonpos.mpr ht))
  rw [density,if_neg h]
  exact (density_bounds hx ht _).1

theorem roof_gap (hx : 0≤x) (ht : 0<t) (_hn : 0<n) :
    roof x t n-floorMass x t n ≤ free t/n := by
  let y := fun i => density x t (edge n i)*(free t/n)
  have he : ∑ i : Fin n,(y (i.val+1)-y i.val)=y n-y 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => y (i+1)-y i),Finset.sum_range_sub]
  rw [roof,floorMass,←Finset.sum_sub_distrib]
  apply he.trans_le
  have hu : 0≤free t/n := div_nonneg (free_pos ht).le (Nat.cast_nonneg _)
  exact (sub_le_self _ (mul_nonneg (density_bounds hx ht.le _).1 hu)).trans
    (mul_le_of_le_one_left hu (density_bounds hx ht.le _).2)

theorem cell_bounds (hx : 0≤x) (ht : 0<t) (hn : 0<n) (i : Fin n) :
    density x t (edge n i.val)*(free t/n) ≤
      free t*(∫ r in edge n i.val..edge n (i.val+1),density x t r) ∧
    free t*(∫ r in edge n i.val..edge n (i.val+1),density x t r) ≤
      density x t (edge n (i.val+1))*(free t/n) := by
  have h := density_mono hx ht.le
  let a := edge n i.val
  let b := edge n (i.val+1)
  have hp : a≤b := (cut_strict zero_lt_one hn).monotone (Nat.le_succ i.val)
  have hi : IntervalIntegrable (density x t) volume a b := h.intervalIntegrable
  have he (r : ℝ) : density x t r*(free t/n)=free t*(∫ _ in a..b,density x t r) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,show b-a=(n:ℝ)⁻¹ from edge_step _ _]
    ring
  rw [he,he (edge n (i.val+1))]
  exact ⟨mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hp intervalIntegrable_const hi (fun _ hy => h hy.1))
    (free_pos ht).le,mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hp hi intervalIntegrable_const (fun _ hy => h hy.2))
    (free_pos ht).le⟩

theorem simple_bounds (hx : 0≤x) (ht : 0<t) (hn : 0<n) :
    floorMass x t n≤simpleTrace x t ∧ simpleTrace x t≤roof x t n := by
  have he : simpleTrace x t=
      ∑ i : Fin n,free t*(∫ r in edge n i.val..edge n (i.val+1),density x t r) := by
    rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range
      (fun i => ∫ r in edge n i..edge n (i+1),density x t r)]
    exact congrArg (free t * ·) (cut_sum zero_lt_one hn
      ((density_mono hx ht.le).intervalIntegrable)).symm
  rw [he]
  exact ⟨Finset.sum_le_sum (fun i _ => (cell_bounds hx ht hn i).1),
    Finset.sum_le_sum (fun i _ => (cell_bounds hx ht hn i).2)⟩

end UV.QuarticTrace