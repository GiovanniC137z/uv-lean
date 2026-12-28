import UV.ZeroCollarUpper
import UV.ZeroCollarGaussian

/-! Sum the exact cell spectra and control the two additional samples per upper cell. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {t : ℝ} {n : ℕ}

def free (t : ℝ) := (√(4*π*t))⁻¹

def levels (t : ℝ) (n : ℕ) (V : ℝ) (k : ℕ) := exp (-t*price n V (k+1))

theorem free_pos (ht : 0<t) : 0<free t := by unfold free;positivity

theorem free_cell (ht : 0<t) (hn : 0<n) :
    √(π/(t*(π*n)^2))/2=free t/n := by
  have h := Real.pi_pos
  unfold free
  rw [Real.sqrt_div h.le,Real.sqrt_mul ht.le,Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity : (0:ℝ)≤4*π),Real.sqrt_mul (by norm_num : (0:ℝ)≤4),
    show √(4:ℝ)=2 by norm_num]
  field_simp
  nlinarith [Real.sq_sqrt h.le]

theorem cell_estimate (ht : 0<t) (hn : 0<n) (V : ℝ) :
    Summable (levels t n V) ∧
    (∑' k,levels t n V k) ≤ exp (-t*V)*(free t/n) ∧
    exp (-t*V)*(free t/n) ≤ exp (-t*V)+∑' k,levels t n V k := by
  have he : levels t n V=fun k => exp (-t*V)*tailGauss (t*(π*n)^2) k := by
    funext k
    unfold levels price tailGauss
    rw [←exp_add]
    push_cast
    congr 1
    ring
  obtain ⟨hi,hu,hl⟩ := gauss_rectangle (show 0<t*(π*n)^2 by positivity)
  rw [free_cell ht hn] at hu hl
  rw [he,tsum_mul_left]
  refine ⟨hi.mul_left _,mul_le_mul_of_nonneg_left hu (exp_nonneg _),?_⟩
  simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left hl (exp_nonneg (-t*V))

theorem cheap_estimate (ht : 0<t) (hn : 0<n) (V : ℝ) :
    (Summable fun k => exp (-t*cheap n V k)) ∧
    (∑' k,exp (-t*cheap n V k)) ≤ 2+exp (-t*V)*(free t/n) := by
  obtain ⟨hi,hu,_⟩ := cell_estimate ht hn V
  have h : Summable (fun k => exp (-t*cheap n V k)) := (summable_nat_add_iff 2).mp hi
  refine ⟨h,?_⟩
  rw [←h.sum_add_tsum_nat_add 2]
  apply add_le_add _ hu
  norm_num [Finset.sum_range_succ,cheap]

end UV.QuarticTrace