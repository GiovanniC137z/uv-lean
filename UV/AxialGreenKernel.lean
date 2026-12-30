import UV.ZeroCollarHolonomy

/-! Exact inverse kernel for an arbitrary real holonomy. The neutral and charged inverses are the same operators as in the periodic heat calculation. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

def profile (d z w : ℝ) : ℝ :=
  if d = 0 then min z w else
  (exp (-|d| * |z-w|) - exp (-|d| * (z+w))) / (2 * |d|)

def K (d r s : ℝ) := r^2*s^2 * profile d (collarDepth r) (collarDepth s)

theorem charged (j : ℝ) (hj : j ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    UV.CollarEigenmode.green (|j|/3) r s =
      r^2*s^2 * profile j (collarDepth r) (collarDepth s) := by
  wlog h : r ≤ s generalizing r s
  · rw [UV.CollarEigenmode.green_symm, this hs hr (le_of_not_ge h)]
    rw [mul_comm (s^2)]
    simp only [profile,if_neg hj,abs_sub_comm (collarDepth s) (collarDepth r),
      add_comm (collarDepth s) (collarDepth r)]
  have hjR : 0 < |j| := by
    apply abs_pos.2
    exact hj
  have hdepth : collarDepth s ≤ collarDepth r := by
    unfold collarDepth
    have hh := inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ hr.le h 3)
    linarith
  let a := |j|
  have ha : a ≠ 0 := hjR.ne'
  unfold UV.CollarEigenmode.green UV.CollarEigenmode.rightSolution UV.CollarEigenmode.barrier
  rw [min_eq_left h, max_eq_right h, profile, if_neg hj, abs_of_nonneg (sub_nonneg.mpr hdepth)]
  have hA : -(a/3)/r^3 + (-(-(a/3)))/s^3 = -a*(collarDepth r - collarDepth s) := by
    unfold collarDepth
    ring
  have hB : -(a/3)/r^3 + (2*(a/3) + (-(a/3))/s^3) = -a*(collarDepth r + collarDepth s) := by
    unfold collarDepth
    ring
  change (r^2*exp (-(a/3)/r^3) * (s^2*exp (-(-(a/3))/s^3) - exp (2*(a/3))*(s^2*exp (-(a/3)/s^3))))/(6*(a/3)) =
    r^2*s^2 * ((exp (-a*(collarDepth r-collarDepth s)) - exp (-a*(collarDepth r+collarDepth s)))/(2*a))
  rw [← hA, ← hB, exp_add, exp_add, exp_add]
  ring

theorem K_zero (hr : 0<r) (hs : 0<s) : K 0 r s=neutralCollarGreen r s := by
  rw [K,neutral_collar_green_exact hr hs]
  simp [profile,collarModeGreen]

theorem depth_pos (h : r∈J) : 0≤collarDepth r := by
  rcases h.2.eq_or_lt with e|e
  · simp [e,collarDepth]
  exact (collarDepth_in_positive_halfline ⟨h.1,e⟩).le

theorem shifted_apply (d : ℝ) (f : RealRadialL2) :
    ∀ᵐ r ∂μ,shiftedGreen d f r = ∫ s,K d r s*f s ∂μ := by
  unfold shiftedGreen
  split
  next h =>
    subst d
    filter_upwards [neutralGreenOperator_coe f,ae_restrict_mem measurableSet_Ioc] with r hr hx
    rw [hr,neutralResponse]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [neutralKernel,if_pos ⟨hx,hs⟩,K_zero hx.1 hs.1]
  next h =>
    filter_upwards [greenOperator_coe (by have := abs_pos.mpr h;positivity : 0 < |d| / 3) f,
      ae_restrict_mem measurableSet_Ioc] with r hr hx
    rw [hr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [collarGreenKernel,if_pos ⟨hx,hs⟩,charged d h hx.1 hs.1,K]

end UV.AxialGreen
