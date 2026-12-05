import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The rotational normal preparation in an angular chart. Components of
one-forms refer to the coordinate coframe (dr,dθ), including when the
orthonormal angular coframe is f(r)dθ. -/
noncomputable section
namespace UV.RotationalNormal
open MeasureTheory Set

abbrev CovectorField := ℝ × ℝ → ℝ × ℝ

/-- Coefficient of the exterior derivative in the ordered chart (r,θ).
The coordinate vector fields commute. -/
def exterior (a : CovectorField) (r θ : ℝ) : ℝ :=
  deriv (fun t => (a (t,θ)).2) r - deriv (fun t => (a (r,t)).1) θ

def wedge (a b : ℝ × ℝ) : ℝ := a.1*b.2 - a.2*b.1

def radialCoframe : CovectorField := fun _ => (1,0)
def angularCoframe (f : ℝ → ℝ) : CovectorField := fun x => (0,f x.1)

/-- The two torsion coefficients for a skew 2-by-2 metric connection,
with ω in its lower-left entry. -/
def cartanTorsion (f : ℝ → ℝ) (ω : CovectorField) (r θ : ℝ) : ℝ × ℝ :=
  (exterior radialCoframe r θ - wedge (ω (r,θ)) (angularCoframe f (r,θ)),
   exterior (angularCoframe f) r θ + wedge (ω (r,θ)) (radialCoframe (r,θ)))

def spinConnection (f : ℝ → ℝ) : CovectorField := fun x => (0,deriv f x.1)

/-- Solving both Cartan torsion equations uniquely gives f'(r)dθ on
the regular part of the chart. Reversing the generator reverses its sign. -/
theorem torsion_zero_iff (f : ℝ → ℝ) (ω : CovectorField) {r : ℝ} (hr : 0 < f r) (θ : ℝ) :
    cartanTorsion f ω r θ = 0 ↔ ω (r,θ) = spinConnection f (r,θ) := by
  simp only [cartanTorsion, exterior, radialCoframe, angularCoframe, spinConnection,
    deriv_const, wedge, zero_sub, sub_zero, mul_zero, mul_one, Prod.mk_eq_zero,
    neg_eq_zero, mul_eq_zero, hr.ne', or_false]
  rw [Prod.ext_iff]
  simp
  intro _
  change deriv f r + -(ω (r,θ)).2 = 0 ↔ (ω (r,θ)).2 = deriv f r
  constructor <;> intro h <;> linarith

/-- Curvature in SO(2) is the exterior derivative of the connection, since
the one-dimensional Lie algebra has zero bracket. -/
theorem spin_curvature (f : ℝ → ℝ) (r θ : ℝ) :
    exterior (spinConnection f) r θ = deriv (deriv f) r := by
  simp [exterior, spinConnection]

/-- Metric inner product on chart tangent vectors in (∂r,∂θ) components. -/
def metricPair (a : ℝ) (u v : ℝ × ℝ) : ℝ := u.1*v.1 + a^2*u.2*v.2

theorem unit_normal_frame {a : ℝ} (ha : 0 < a) :
    metricPair a (1,0) (1,0) = 1 ∧ metricPair a (1,0) (0,a⁻¹) = 0 ∧
      metricPair a (0,a⁻¹) (0,a⁻¹) = 1 := by
  simp [metricPair, pow_two, ha.ne']

/-- Evaluation of the oriented curvature two-form on the orthonormal
frame, squared and multiplied by the chart volume sqrt(det g). -/
def curvatureDensity (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  let Ω := exterior (spinConnection f) r θ
  (Ω * wedge (1,0) (0,(f r)⁻¹))^2 * Real.sqrt (1 * (f r)^2)

theorem curvature_density (f : ℝ → ℝ) {r : ℝ} (hr : 0 < f r) (θ : ℝ) :
    curvatureDensity f r θ = |deriv (deriv f) r|^2 / f r := by
  simp only [curvatureDensity, spin_curvature, wedge, mul_zero, one_mul, sub_zero,
    Real.sqrt_sq hr.le, sq_abs]
  field_simp

/-- Integrating against the normalized angular Haar density dθ/(2π)
gives the manuscript action on 0<r<1. Values at the degenerate tip
are outside the integration domain. -/
theorem radial_curvature_action (f : ℝ → ℝ) (hf : ∀ r ∈ Ioo (0:ℝ) 1, 0 < f r) :
    (∫ r in Ioo (0:ℝ) 1, (∫ θ in (0:ℝ)..(2*Real.pi), curvatureDensity f r θ) / (2*Real.pi)) =
    ∫ r in Ioo (0:ℝ) 1, |deriv (deriv f) r|^2 / f r := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  simp_rw [curvature_density f (hf r hr)]
  rw [intervalIntegral.integral_const]
  simp [Real.pi_ne_zero]

/-- The prescribed quartic profile has constant curvature-square volume
density 144 on the open proper interval, hence the stated action value. -/
theorem quartic_curvature_action :
    (∫ r in Ioo (0:ℝ) 1, (∫ θ in (0:ℝ)..(2*Real.pi),
      curvatureDensity (fun t => t^4) r θ) / (2*Real.pi)) = 144 := by
  rw [radial_curvature_action _ (fun r hr => pow_pos hr.1 _)]
  have h₁ : deriv (fun t : ℝ => t^4) = fun t => 4*t^3 := by
    funext t
    simp
  have h₂ : deriv (fun t : ℝ => 4*t^3) = fun t => 12*t^2 := by
    funext t
    convert (((hasDerivAt_pow 3 t).const_mul 4).deriv) using 1
    norm_num
    ring
  rw [h₁,h₂]
  calc
    _ = ∫ _ in Ioo (0:ℝ) 1, (144:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [sq_abs]
      field_simp [hr.1.ne']
      ring
    _ = _ := by simp

end UV.RotationalNormal
