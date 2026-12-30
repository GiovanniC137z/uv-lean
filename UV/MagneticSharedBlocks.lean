import UV.MagneticHistory
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! One common realization of the random area in both determinants.
The off-diagonal factors themselves need never be divided by. -/
noncomputable section
open MeasureTheory
namespace UV.MagneticReturn

def ρ : ℝ := 1/4
def Z (k a : ℝ) := 1-ρ*χ (k+a)
def joint (k l a : ℝ) := 1-ρ*(χ (k+a)+χ (l+a))+ρ^2*χ (k+l+2*a)
def block (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,u;v,1]
def single (k a x : ℝ) : ℂ := 1-(ρ:ℂ)*phase (k+a) x

theorem block_value {k a x : ℝ} {u v : ℂ}
    (h : u*v = (ρ:ℂ)*phase (k+a) x) : (block u v).det = single k a x := by
  rw [block,Matrix.det_fin_two]
  simpa [single] using congrArg (fun z : ℂ => 1-z) h

theorem same_area (k l a x : ℝ) :
    single k a x * single l a x =
      1-(ρ:ℂ)*(phase (k+a) x + phase (l+a) x) + (ρ:ℂ)^2*phase (k+l+2*a) x := by
  rw [show k+l+2*a = k+a+(l+a) by ring,←phase_product (k+a) (l+a),single,single]
  ring

theorem Z_lower (k l a : ℝ) : 3/4 ≤ Z k a ∧ 1/2 ≤ joint k l a := by
  unfold Z joint ρ
  constructor <;> linarith [(χ_bound (k+a)).2,(χ_bound (l+a)).2,(χ_bound (k+l+2*a)).1]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ}

theorem block_average (hX : Measurable X)
    (he : ∀ s, (∫ ω, phase s (X ω) ∂μ) = (χ s:ℂ)) (k a : ℝ)
    {u v : Ω → ℂ} (hu : ∀ ω, u ω * v ω = (ρ:ℂ)*phase (k+a) (X ω)) :
    (∫ ω, (block (u ω) (v ω)).det ∂μ) = (Z k a:ℂ) := by
  simp_rw [block_value (hu _),single]
  rw [integral_sub (integrable_const _) ((phase_int hX _).const_mul _),
    integral_const_mul,he,integral_const]
  simp [Z]

theorem joint_average (hX : Measurable X)
    (he : ∀ s, (∫ ω, phase s (X ω) ∂μ) = (χ s:ℂ)) (k l a : ℝ)
    {u v r w : Ω → ℂ}
    (hu : ∀ ω, u ω * v ω = (ρ:ℂ)*phase (k+a) (X ω))
    (hr : ∀ ω, r ω * w ω = (ρ:ℂ)*phase (l+a) (X ω)) :
    (∫ ω, (block (u ω) (v ω)).det * (block (r ω) (w ω)).det ∂μ) =
      (joint k l a:ℂ) := by
  have hi := phase_int (μ:=μ) hX
  have h1 : Integrable (fun ω => (ρ:ℂ)*(phase (k+a) (X ω)+phase (l+a) (X ω))) μ :=
    ((hi (k+a)).add (hi (l+a))).const_mul (ρ:ℂ)
  have h0 : Integrable (fun ω => 1-(ρ:ℂ)*(phase (k+a) (X ω)+phase (l+a) (X ω))) μ :=
    (integrable_const (1:ℂ)).sub h1
  have h2 := (hi (k+l+2*a)).const_mul ((ρ:ℂ)^2)
  simp_rw [block_value (hu _),block_value (hr _),same_area]
  rw [integral_add h0 h2,integral_sub (integrable_const _) h1,
    integral_const_mul,integral_const_mul,integral_add (hi _) (hi _),
    he,he,he,integral_const]
  simp [joint]

end UV.MagneticReturn
