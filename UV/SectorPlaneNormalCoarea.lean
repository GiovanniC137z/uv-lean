import UV.SectorPlaneSourceDensity
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! In the equal-component chart the distinguished GT coordinate is the left
summand. There are `n` coordinate differences and `n+1` GT axes. -/

noncomputable section
namespace UV.SectorPlane
open MeasureTheory Matrix
open scoped RealInnerProductSpace

abbrev GTAxes (n : ℕ) := Unit ⊕ Fin n
abbrev EqualGT (n : ℕ) := EuclideanSpace ℝ (GTAxes n)

/-- Each row subtracts the distinguished coordinate from a different axis. -/
def differenceMatrix (n : ℕ) : Matrix (Fin n) (GTAxes n) ℝ :=
  fromCols (replicateCol Unit (fun _ => -1)) (1 : Matrix (Fin n) (Fin n) ℝ)

theorem difference_coordinates (n : ℕ) (x : GTAxes n → ℝ) (i : Fin n) :
    (differenceMatrix n).mulVec x i=x (.inr i)-x (.inl ()) := by
  simp [differenceMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    Matrix.fromCols, Matrix.replicateCol, sub_eq_add_neg, add_comm]

theorem difference_gram (n : ℕ) :
    differenceMatrix n*(differenceMatrix n).transpose =
      1 + replicateCol Unit (fun _ : Fin n => (1:ℝ))*replicateRow Unit (fun _ : Fin n => (1:ℝ)) := by
  rw [differenceMatrix,transpose_fromCols,fromCols_mul_fromRows,transpose_one,mul_one,add_comm]
  congr 1
  ext i j
  simp [Matrix.mul_apply,Matrix.replicateCol,Matrix.replicateRow]

theorem difference_gram_det (n : ℕ) :
    (differenceMatrix n*(differenceMatrix n).transpose).det=(n:ℝ)+1 := by
  rw [difference_gram,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,add_comm]

def equalGTPoint (n : ℕ) (t : ℝ) : EqualGT n := WithLp.toLp 2 (fun _ => t)

private theorem sqrt_axes_pos (n : ℕ) : 0 < Real.sqrt ((n:ℝ)+1) := by positivity

/-- The diagonal has unit norm only after dividing each entry by the square root of K. -/
def equalCarrier (n : ℕ) : UnitVector (EqualGT n) :=
  ⟨equalGTPoint n (Real.sqrt ((n:ℝ)+1))⁻¹, by
    have hs := Real.sq_sqrt (show (0:ℝ)≤(n:ℝ)+1 by positivity)
    have hp := sqrt_axes_pos n
    have h : ‖equalGTPoint n (Real.sqrt ((n:ℝ)+1))⁻¹‖^2=1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [equalGTPoint,Real.norm_eq_abs,sq_abs,inv_pow,hs,Fintype.card_sum]
      field_simp
      ring
    nlinarith [norm_nonneg (equalGTPoint n (Real.sqrt ((n:ℝ)+1))⁻¹)]⟩

theorem equalCarrier_scale (n : ℕ) (t : ℝ) :
    t • (equalCarrier n : EqualGT n)=equalGTPoint n ((Real.sqrt ((n:ℝ)+1))⁻¹*t) := by
  ext i
  change t*(Real.sqrt ((n:ℝ)+1))⁻¹=(Real.sqrt ((n:ℝ)+1))⁻¹*t
  ring

/-- The conditional product of the individual coordinate Diracs is a genuine measure,
including the empty product in one ambient GT dimension. -/
theorem coordinate_dirac_product (n : ℕ) (t : ℝ) :
    Measure.pi (fun _ : Fin n => Measure.dirac t)=Measure.dirac (fun _ : Fin n => t) := by
  classical
  apply Measure.pi_eq
  intro s _
  by_cases h : ∀ i, t∈s i
  · have h' : (fun _ : Fin n => t) ∈ Set.univ.pi s := Set.mem_univ_pi.mpr h
    rw [Measure.dirac_apply_of_mem h']
    simp [Measure.dirac_apply_of_mem, h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have h' : (fun _ : Fin n => t) ∉ Set.univ.pi s := fun hh => hi (Set.mem_univ_pi.mp hh i)
    have zeroAt : Measure.dirac t (s i)=0 := by simp [Measure.dirac_apply,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) zeroAt]
    simp [Measure.dirac_apply,h']

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- Equality on test functions between arclength on the affine diagonal and the
coordinate-difference delta multiplied by its Gram Jacobian. -/
theorem equal_component_normal_delta (n : ℕ) (b : ℝ) (F : EqualGT n → B) :
    (∫ u : ℝ, F ((u+b) • (equalCarrier n : EqualGT n))) =
      Real.sqrt ((n:ℝ)+1) • ∫ t : ℝ, ∫ y : Fin n → ℝ,
        F (WithLp.toLp 2 (Sum.elim (fun _ : Unit => t) y)) ∂Measure.pi (fun _ => Measure.dirac t) := by
  simp_rw [coordinate_dirac_product,integral_dirac,equalCarrier_scale]
  rw [integral_add_right_eq_self (fun u : ℝ => F (equalGTPoint n ((Real.sqrt ((n:ℝ)+1))⁻¹*u))) b,
    Measure.integral_comp_inv_mul_left (fun t => F (equalGTPoint n t)), abs_of_pos (sqrt_axes_pos n)]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  congr 2
  funext i
  cases i <;> rfl

end UV.SectorPlane
