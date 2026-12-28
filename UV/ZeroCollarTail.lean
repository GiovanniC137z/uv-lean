import UV.ZeroCollarStep

/-! Explicit telescoping bound for the sum of the absolute paired losses. The constant is independent of time and of the fractional part of the holonomy. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {F : ℝ → ℝ} {a j : ℝ}

theorem next_slope (h : Control F) (hj : 1≤j) : slope F (j+1)≤slope F j := by
  have h₁ : j^2<(j+1)^2 := by nlinarith
  have h₂ : (j+1)^2<(j+1+1)^2 := by nlinarith
  have h₃ := Bend.secants h.bend (sq_nonneg _) h₁.le h₂.le
  rw [show (j+1)^2-j^2=2*j+1 by ring,show (j+1+1)^2-(j+1)^2=2*(j+1)+1 by ring] at h₃
  rw [slope,slope,div_le_div_iff₀ (by linarith : 0<2*(j+1)+1) (by linarith : 0<2*j+1)]
  exact (mul_comm ..).trans_le (h₃.trans_eq (mul_comm ..))

theorem root_step (hj : 1≤j) :
    20/(j*√j)≤120/√j-120/√(j+1) := by
  let x := √j
  let y := √(j+1)
  have hp : 0<j := by linarith
  have hx : 0<x := sqrt_pos.mpr hp
  have hy : 0<y := sqrt_pos.mpr (by positivity)
  have hx' : x^2=j := sq_sqrt hp.le
  have hy' : y^2=j+1 := sq_sqrt (by positivity)
  have h : y≤2*x := by nlinarith
  have he : y*(x+y)≤6*j := by
    apply (mul_le_mul h (show x+y≤3*x by linarith) (by positivity) (by positivity)).trans
    nlinarith only [hx']
  have hr : 120/x-120/y=120/(x*y*(x+y)) := by
    have h1 : (y-x)*(x+y)=1 := by nlinarith only [hx',hy']
    field_simp
    nlinarith only [h1]
  change 20/(j*x)≤120/x-120/y
  rw [hr,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hx.le]

theorem slope_rate (h : Control F) (hj : 1≤j) : slope F j≤20/(j*√j) := by
  have hp : 0<j := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hp)
  rw [show √j*(slope F j*(j*√j))=j^2*slope F j by
        linear_combination (j*slope F j)*sq_sqrt hp.le,mul_comm _ 20]
  exact slope_major h hj

def reservoir (F : ℝ → ℝ) (a j : ℝ) := a*gap F j+480/√j

theorem reservoir_bounds (h : Control F) (ha : 0≤a) (hb : a≤1) (hj : 1≤j) :
    0≤reservoir F a j ∧ reservoir F a j≤540/√j := by
  have hp : 0<j := by linarith
  refine ⟨add_nonneg (mul_nonneg ha (gap_nn h hp.le)) (by positivity),?_⟩
  have hg : gap F j≤60/√j := by
    rw [←slope_id F hp.le]
    apply (mul_le_mul (show 2*j+1≤3*j by linarith) (slope_rate h hj)
      (slope_nn h hp.le) (by positivity)).trans_eq
    field_simp
    ring
  apply (add_le_add ((mul_le_of_le_one_left (gap_nn h hp.le) hb).trans hg)
    (le_refl (480/√j))).trans_eq
  ring

theorem tail_step (h : Control F) (ha : 0≤a) (hb : a≤1) (hj : 1≤j) :
    |paired F a (j+1)|≤reservoir F a j-reservoir F a (j+1) := by
  have hp := pair_bound h ha hb (show 1≤j+1 by linarith)
  rw [add_sub_cancel_right] at hp
  unfold reservoir
  have hu := (slope_rate h hj).trans (root_step hj)
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [hp,next_slope h hj,hu]

end UV.QuarticTrace