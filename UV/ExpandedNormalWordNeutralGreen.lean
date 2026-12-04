import UV.ContinueNeutralGreenDefinition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The neutral radial Green formula solves the actual inhomogeneous
equation `-u'' + (2/r²)u = f`. The Wronskian and the integral
representation are proved here, rather than supplied as hypotheses.
-/

noncomputable section
open Real Set Filter MeasureTheory

namespace UV.ExpandedNormalWord

open UV.RoughCurvature

def neutralLeft (r : ℝ) : ℝ := r ^ 2
def neutralLeftD (r : ℝ) : ℝ := 2 * r
def neutralRight (r : ℝ) : ℝ := r⁻¹ - r ^ 2
def neutralRightD (r : ℝ) : ℝ := -(r ^ 2)⁻¹ - 2 * r

theorem neutralLeft_hasDerivAt (r : ℝ) :
    HasDerivAt neutralLeft (neutralLeftD r) r := by
  simpa [neutralLeft, neutralLeftD] using (hasDerivAt_id r).pow 2

theorem neutralLeft_laplacian {r : ℝ} (hr : 0 < r) :
    HasDerivAt neutralLeftD ((2 / r ^ 2) * neutralLeft r) r := by
  convert (hasDerivAt_id r).const_mul 2 using 1
  simp only [neutralLeft, mul_one]
  field_simp

theorem neutralRight_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt neutralRight (neutralRightD r) r := by
  simpa [neutralRight, neutralRightD] using
    (hasDerivAt_inv hr.ne').sub ((hasDerivAt_id r).pow 2)

theorem neutralRight_laplacian {r : ℝ} (hr : 0 < r) :
    HasDerivAt neutralRightD ((2 / r ^ 2) * neutralRight r) r := by
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa only [neutralLeft, neutralLeftD] using neutralLeft_hasDerivAt r
  convert (hs.inv (pow_ne_zero 2 hr.ne')).neg.sub
    ((hasDerivAt_id r).const_mul 2) using 1
  simp only [neutralRight, mul_one]
  field_simp

theorem neutral_wronskian {r : ℝ} (hr : 0 < r) :
    neutralLeftD r * neutralRight r - neutralLeft r * neutralRightD r = 3 := by
  unfold neutralLeftD neutralRight neutralLeft neutralRightD
  field_simp
  ring

theorem neutralCollarGreen_fundamental_formula (r s : ℝ) :
    neutralCollarGreen r s = neutralLeft (min r s) * neutralRight (max r s) / 3 := rfl

theorem neutralCollarGreen_dirichlet_values (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    neutralCollarGreen 0 s = 0 ∧ neutralCollarGreen 1 s = 0 := by
  simp [neutralCollarGreen, min_eq_left hs.1, max_eq_right hs.1,
    min_eq_right hs.2, max_eq_left hs.2]

def neutralGreenApplied (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (neutralRight r * (∫ s in (0 : ℝ)..r, neutralLeft s * f s) +
    neutralLeft r * (∫ s in r..(1 : ℝ), neutralRight s * f s)) / 3

def neutralGreenGradient (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (neutralRightD r * (∫ s in (0 : ℝ)..r, neutralLeft s * f s) +
    neutralLeftD r * (∫ s in r..(1 : ℝ), neutralRight s * f s)) / 3

theorem neutralGreenApplied_boundary_values (f : ℝ → ℝ) :
    neutralGreenApplied f 0 = 0 ∧ neutralGreenApplied f 1 = 0 := by
  simp [neutralGreenApplied, neutralRight, neutralLeft]

/-- A continuous forcing term is solved by the explicitly constructed
neutral Green integral, with the correct unit source normalization. -/
theorem neutralGreen_solves (f : ℝ → ℝ) (hf : Continuous f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (neutralGreenApplied f) (neutralGreenGradient f r) r ∧
      HasDerivAt (neutralGreenGradient f)
        ((2 / r ^ 2) * neutralGreenApplied f r - f r) r := by
  let U := fun x => ∫ s in (0 : ℝ)..x, neutralLeft s * f s
  let V := fun x => ∫ s in x..(1 : ℝ), neutralRight s * f s
  have hmL : Continuous (fun s => neutralLeft s * f s) :=
    (continuous_id.pow 2).mul hf
  have hmR : ContinuousOn (fun s => neutralRight s * f s) (Ioi (0 : ℝ)) :=
    fun s hs => ((neutralRight_hasDerivAt hs).continuousAt.mul
      hf.continuousAt).continuousWithinAt
  have hU : HasDerivAt U (neutralLeft r * f r) r := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hmL.intervalIntegrable _ _
    · exact hmL.stronglyMeasurableAtFilter _ _
    · exact hmL.continuousAt
  have hV : HasDerivAt V (-(neutralRight r * f r)) r := by
    apply intervalIntegral.integral_hasDerivAt_left
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2.le]
      exact hmR.mono fun _ ht => hr.1.trans_le ht.1
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hmR r hr.1
    · exact (neutralRight_hasDerivAt hr.1).continuousAt.mul hf.continuousAt
  constructor
  · convert (((neutralRight_hasDerivAt hr.1).mul hU).add
      ((neutralLeft_hasDerivAt r).mul hV)).div_const 3 using 1
    change (_ + _) / 3 = (_ + _) / 3
    dsimp only [U, V]
    ring
  · convert (((neutralRight_laplacian hr.1).mul hU).add
      ((neutralLeft_laplacian hr.1).mul hV)).div_const 3 using 1
    change (2 / r ^ 2) * ((neutralRight r * U r + neutralLeft r * V r) / 3) - f r = _
    change _ = (((2 / r ^ 2) * neutralRight r * U r +
      neutralRightD r * (neutralLeft r * f r)) +
      ((2 / r ^ 2) * neutralLeft r * V r +
        neutralLeftD r * (-(neutralRight r * f r)))) / 3
    linear_combination (f r / 3) * (neutral_wronskian hr.1)

/-- The ODE solution above is precisely the integral of the neutral
radial kernel, not merely an abstract solution with the same source. -/
theorem neutralGreenApplied_eq_integral (f : ℝ → ℝ) (hf : Continuous f)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    neutralGreenApplied f r =
      ∫ s in (0 : ℝ)..1, neutralCollarGreen r s * f s := by
  let L := fun s => neutralRight r / 3 * (neutralLeft s * f s)
  let R := fun s => neutralLeft r / 3 * (neutralRight s * f s)
  have h₁ (s) (hs : s ∈ uIcc 0 r) : neutralCollarGreen r s * f s = L s := by
    rw [uIcc_of_le hr.1.le] at hs
    rw [neutralCollarGreen_fundamental_formula, min_eq_right hs.2, max_eq_left hs.2]
    dsimp only [L]
    ring
  have h₂ (s) (hs : s ∈ uIcc r 1) : neutralCollarGreen r s * f s = R s := by
    rw [uIcc_of_le hr.2.le] at hs
    rw [neutralCollarGreen_fundamental_formula, min_eq_left hs.1, max_eq_right hs.1]
    dsimp only [R]
    ring
  have hL : IntervalIntegrable (fun s => neutralCollarGreen r s * f s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr (f := L) _ h₁
    exact (continuous_const.mul ((continuous_id.pow 2).mul hf)).continuousOn
  have hR : IntervalIntegrable (fun s => neutralCollarGreen r s * f s) volume r 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr (f := R) _ h₂
    rw [uIcc_of_le hr.2.le]
    have hm : ContinuousOn neutralRight (Icc r 1) := fun s hs =>
      (neutralRight_hasDerivAt (hr.1.trans_le hs.1)).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (hm.mul hf.continuousOn)
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR,
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂]
  dsimp only [L, R, neutralGreenApplied]
  simp only [intervalIntegral.integral_const_mul]
  ring

end UV.ExpandedNormalWord
