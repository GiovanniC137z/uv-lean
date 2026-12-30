import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Dual-frame calculation for the charged angular sector. A horizontal path
may use any chart line with the prescribed tangent at the evaluation point.
The scalar form equality is pointwise, hence valid also at infinite cost. -/
noncomputable section

open MeasureTheory Real Matrix Set
open scoped ENNReal
namespace UV.CircleAction

abbrev Carrier := EuclideanSpace ℝ (Fin 4)
abbrev Base := Fin 4 ⊕ Unit
abbrev Axis := Base ⊕ Unit
abbrev Connection := Fin 4 → ℝ

def horizontalPart (e : ℝ) (b : Connection) : Base → ℝ :=
  Sum.elim (fun i => e*b i) (fun _ => 0)

def coframe (f e : ℝ) (b : Connection) : Matrix Axis Axis ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ i => f * horizontalPart e b i) (f • 1)

def dual (f e : ℝ) (b : Connection) : Matrix Axis Axis ℝ :=
  Matrix.fromBlocks 1 0 (Matrix.of fun _ i => -horizontalPart e b i) (f⁻¹ • 1)

theorem dual_frame {f : ℝ} (hf : 0 < f) (e : ℝ) (b : Connection) :
    coframe f e b * dual f e b = 1 ∧
    √((coframe f e b)ᵀ * coframe f e b).det = f := by
  have h : (coframe f e b).det = f := by
    rw [coframe,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,Matrix.det_smul,Matrix.det_one]
    simp
  constructor
  · rw [coframe,dual,Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      smul_mul_assoc,smul_smul,mul_inv_cancel₀ hf.ne',one_smul]
    have Hz : (Matrix.of fun (_:Unit) i => -horizontalPart e b i) = - Matrix.of
        (fun (_:Unit) i => horizontalPart e b i) := rfl
    rw [Hz,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,smul_neg]
    have hm : Matrix.of (fun (_:Unit) i => f * horizontalPart e b i) =
        f • Matrix.of (fun (_:Unit) i => horizontalPart e b i) := rfl
    rw [hm, add_neg_cancel]
    exact Matrix.fromBlocks_one
  · rw [Matrix.det_mul, Matrix.det_transpose,h,← sq,Real.sqrt_sq hf.le]

def character (j : ℤ) (θ : ℝ) : ℂ := Complex.exp ((↑(j:ℝ) : ℂ) * θ * Complex.I)

theorem unit_character (j : ℤ) (θ : ℝ) : ‖character j θ‖ = 1 := by
  simpa only [character,Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I ((j:ℝ)*θ)

theorem frame_derivative (j : ℤ) (θ a : ℝ) (φ : ℝ → ℂ)
    (hφ : DifferentiableAt ℝ φ 0) :
    deriv (fun s : ℝ => character j (θ + s*a) * φ s) 0 =
      character j θ * (deriv φ 0 + Complex.I * (j:ℂ) * a * φ 0) := by
  have hθ := ((((hasDerivAt_id' (0:ℝ)).mul_const a).const_add θ).ofReal_comp.const_mul
    (↑(j:ℝ) : ℂ)).mul_const Complex.I
  unfold character
  rw [(hθ.cexp.fun_mul hφ.hasDerivAt).deriv]
  simp
  ring

/-- Derivatives along the horizontal, radial and unit angular vectors. -/
def raw (j : ℤ) (e θ f : ℝ) (b : Connection)
    (x : Fin 4 → ℝ → ℂ) (r : ℝ → ℂ) (z : ℂ) : ℝ :=
  (∑ i, ‖deriv (fun s : ℝ => character j (θ + s * (-(e*b i))) * x i s) 0‖^2) +
  ‖deriv (fun s : ℝ => character j (θ+s*0) * r s) 0‖^2 +
  ‖deriv (fun s : ℝ => character j (θ+s*f⁻¹) * z) 0‖^2

def reduced (j : ℤ) (e f : ℝ) (b : Connection)
    (x : Fin 4 → ℝ → ℂ) (r : ℝ → ℂ) (z : ℂ) : ℝ :=
  (∑ i, ‖deriv (x i) 0 - Complex.I*j*e*b i*z‖^2) +
  ‖deriv r 0‖^2 + (j:ℝ)^2 * (f⁻¹)^2 * ‖z‖^2

theorem angular_selection (j : ℤ) (e θ f : ℝ) (b : Connection)
    (x : Fin 4 → ℝ → ℂ) (r : ℝ → ℂ) (z : ℂ)
    (hx : ∀ i, DifferentiableAt ℝ (x i) 0) (hr : DifferentiableAt ℝ r 0)
    (hx0 : ∀ i, x i 0 = z) :
    raw j e θ f b x r z = reduced j e f b x r z := by
  have hor (i) : ‖deriv (fun s : ℝ => character j (θ + s * (-(e*b i))) * x i s) 0‖ =
      ‖deriv (x i) 0 - Complex.I*j*e*b i*z‖ := by
    rw [frame_derivative j θ _ (x i) (hx i),norm_mul,unit_character,one_mul,hx0]
    congr 1
    push_cast
    ring
  unfold raw reduced
  simp_rw [hor]
  rw [frame_derivative j θ 0 r hr,
    frame_derivative j θ f⁻¹ (fun _ => z) (differentiableAt_const _),
    norm_mul,unit_character,one_mul,norm_mul,unit_character,one_mul]
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,add_zero,deriv_const',zero_add,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]

def radialLine (φ : Carrier → ℝ → ℂ) (p : Carrier × ℝ) (s : ℝ) := φ p.1 (p.2+s)
def spatialLine (φ : Carrier → ℝ → ℂ) (p : Carrier × ℝ) (i : Fin 4) (s : ℝ) :=
  φ (p.1 + s • EuclideanSpace.single i 1) p.2

/-- Per unit angular measure. The point in the circle is arbitrary. -/
theorem dirichlet_form (j : ℤ) (e θ : ℝ) (f : ℝ → ℝ)
    (b : Carrier × ℝ → Connection) (φ : Carrier → ℝ → ℂ) (S : Set (Carrier × ℝ))
    (hf : ∀ p ∈ S, 0 < f p.2)
    (hx : ∀ p ∈ S, ∀ i, DifferentiableAt ℝ (spatialLine φ p i) 0)
    (hr : ∀ p ∈ S, DifferentiableAt ℝ (radialLine φ p) 0) (hS : MeasurableSet S) :
    (∫⁻ p in S, ENNReal.ofReal
      (√((coframe (f p.2) e (b p))ᵀ * coframe (f p.2) e (b p)).det *
        raw j e θ (f p.2) (b p) (spatialLine φ p) (radialLine φ p) (φ p.1 p.2))) =
    ∫⁻ p in S, ENNReal.ofReal (f p.2 *
      reduced j e (f p.2) (b p) (spatialLine φ p) (radialLine φ p) (φ p.1 p.2)) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [(dual_frame (hf p hp) e (b p)).2, angular_selection _ _ _ _ _ _ _ _ (hx p hp) (hr p hp)
    (fun _ => by simp [spatialLine])]

end UV.CircleAction
