import UV.AxialComplex

/-! Haar-normalized Fourier coordinates for the boundary Sobolev space, including the minimization over all modes. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.HolonomyBoundary

open UV.RoughCurvature UV.ExpandedNormalWord UV.AbsoluteContinuity
variable {b r t a : ℝ} {v : ℝ → ℝ}

abbrev Family := ℤ → ℝ → ℂ

def halfSpace (g : ℤ → ℂ) := Summable fun j : ℤ => (1+|(j:ℝ)|)*‖g j‖^2
def weight (a : ℝ) (j : ℤ) := |(j:ℝ)-a|
def fee (a : ℝ) (g : ℤ → ℂ) (j : ℤ) := weight a j*‖g j‖^2
def total (a : ℝ) (g : ℤ → ℂ) := ∑' j,fee a g j
def pay (a : ℝ) (w : Family) := ∑' j,mode (weight a j) (w j)
def fit (a : ℝ) (g : ℤ → ℂ) (w : Family) := ∀ j,extendsData (weight a j) (g j) (w j)
def minimizer (a : ℝ) (g : ℤ → ℂ) : Family := fun j => solution (weight a j) (g j)

variable {g : ℤ → ℂ}

theorem fee_nn (a : ℝ) (g : ℤ → ℂ) (j : ℤ) : 0≤fee a g j := by
  unfold fee weight
  positivity

theorem data_mass (hg : halfSpace g) : Summable fun j => ‖g j‖^2 := by
  unfold halfSpace at hg
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) hg
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))

theorem cost_summable (hg : halfSpace g) (a : ℝ) : Summable (fee a g) := by
  unfold halfSpace at hg
  refine Summable.of_nonneg_of_le (fee_nn a g) (fun j => ?_) (hg.mul_left (1+|a|))
  change |(j:ℝ)-a| *‖g j‖^2 ≤ (1+|a|)*((1+|(j:ℝ)|)*‖g j‖^2)
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (abs_sub _ _).trans (by nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg (j:ℝ))])

theorem minimum_all (hg : halfSpace g) (a : ℝ) :
    fit a g (minimizer a g) ∧ pay a (minimizer a g)=ENNReal.ofReal (total a g) ∧
      ∀ w,fit a g w → ENNReal.ofReal (total a g)≤pay a w := by
  have hs (j : ℤ) := solve (abs_nonneg ((j:ℝ)-a)) (g j)
  have he : ENNReal.ofReal (total a g)=∑' j,ENNReal.ofReal (fee a g j) :=
    ENNReal.ofReal_tsum_of_nonneg (fee_nn _ _) (cost_summable hg a)
  rw [he]
  exact ⟨fun j => (hs j).1,tsum_congr (fun j => (hs j).2),fun w hw =>
    ENNReal.tsum_le_tsum fun j => mode_lower (hw j) (abs_nonneg _)⟩

end UV.HolonomyBoundary
