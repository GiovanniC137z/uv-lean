import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-! Resolvent formula on the Euclidean spectral strip. The two
horizontal lines concern the dimensionless Dirac eigenvalue only.
They do not change the sector-plane pole prescription. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

def band := {z : ℂ | |z.im|≤1}
def Frame (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f band ∧ ∃ C : ℝ,∀ z∈band,‖f z‖≤C

def point (x y : ℝ) : ℂ := x+y*Complex.I
def rim (x : ℝ) (s : Bool) := point x (if s then 1 else -1)
def boundary (f : ℂ → ℂ) (p x : ℝ) :=
  f (rim x false)/(rim x false-p)-f (rim x true)/(rim x true-p)

theorem point_re (x y : ℝ) : (point x y).re=x := by simp [point]
theorem point_im (x y : ℝ) : (point x y).im=y := by simp [point]

theorem rim_mem (x : ℝ) (s : Bool) : rim x s∈band := by
  cases s <;> simp [rim,band,point_im]

theorem rim_far (x : ℝ) (s : Bool) (p : ℝ) : 1≤‖rim x s-p‖ := by
  have h := abs_im_le_norm (rim x s-(p:ℂ))
  cases s <;> simpa [rim,point_im] using h

theorem no_zero (x : ℝ) (s : Bool) (p : ℝ) : rim x s-(p:ℂ)≠0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (rim_far x s p))

theorem rim_diff (x p : ℝ) :
    (rim x false-(p:ℂ))⁻¹-(rim x true-(p:ℂ))⁻¹=
      (2*Complex.I)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
  have he : (rim x false-(p:ℂ))*(rim x true-(p:ℂ))=↑(1+(x-p)^2:ℝ) := by
    rw [Complex.ext_iff]
    simp only [mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,rim,point_re,point_im]
    norm_num
    ring
  rw [inv_sub_inv (no_zero x false p) (no_zero x true p),he,Complex.ofReal_inv]
  rw [div_eq_mul_inv]
  congr 1
  simp [rim,point]
  ring

theorem divide_rim (f : ℂ → ℂ) (p x : ℝ) :
    boundary f p x=dslope f (p:ℂ) (rim x false)-dslope f (p:ℂ) (rim x true)+
      (2*Complex.I*f p)*(((1+(x-p)^2)⁻¹:ℝ):ℂ) := by
  rw [dslope_of_ne f (sub_ne_zero.mp (no_zero x false p)),
    dslope_of_ne f (sub_ne_zero.mp (no_zero x true p)),slope_def_field,slope_def_field,
    boundary]
  simp only [div_eq_mul_inv]
  linear_combination f p * rim_diff x p

theorem row_integral (p : ℝ) :
    Integrable (fun x : ℝ => (((1+(x-p)^2)⁻¹:ℝ):ℂ)) ∧
      (∫ x : ℝ,(((1+(x-p)^2)⁻¹:ℝ):ℂ))=(Real.pi:ℂ) := by
  have he : (∫ x : ℝ,(((1+(x-p)^2)⁻¹:ℝ):ℂ))=(Real.pi:ℂ) := by
    rw [integral_complex_ofReal,integral_sub_right_eq_self (fun y : ℝ => (1+y^2)⁻¹)]
    exact congrArg Complex.ofReal integral_univ_inv_one_add_sq
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by exact_mod_cast Real.pi_ne_zero)),he⟩

end UV.PairPlane.Diagonal
