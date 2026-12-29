import UV.MagneticConversionClusterLinked
import UV.ContinuationSectorPlane
import Mathlib.MeasureTheory.Integral.Gamma

/-! The free massive covariance in four-dimensional heat coordinates. Compact smearing can have either sign. Normalization and positive semidefiniteness are the defining data of a standard Gaussian field. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Conversion

set_option maxHeartbeats 1300000

open Matrix ProbabilityTheory
open scoped MatrixOrder
namespace Cluster
variable {ι:Type} [Fintype ι] [DecidableEq ι]
open UV.SectorPlane
local notation "S" => Spatial

def heat (s t:ℝ) (z:S):ℝ:=exp (-((‖z‖^2+t^2)/(4*s)))

def smooth (h:S→ℝ) (s t:ℝ) (x:S):ℝ:=
  ∫ z:S × S,h z.1*h z.2*heat s t (x+z.1-z.2)

def massive (M:ℝ) (h:S→ℝ) (t:ℝ) (x:S):ℝ:=
  (16*π^2)⁻¹*∫ s in Ioi (0:ℝ),exp (-(M^2)*s)/s^2*smooth h s t x

structure Field where
  M:ℝ
  positive:0<M
  h:S→ℝ
  cont:Continuous h
  support:HasCompactSupport h
  variance:massive M h 0 0=1
  gaussian:∀ (J:Type) [Fintype J] (t:J→ℝ) (x:J→S),
    (Matrix.of (fun i j=>massive M h (t i-t j) (x i-x j))).PosSemidef

def Field.cov (F:Field) (t:ι→ℝ) (x:ι→S):Cov ι:=
  Matrix.of (fun i j=>massive F.M F.h (t i-t j) (x i-x j))

omit [DecidableEq ι] in
theorem Field.corr (F:Field) (t:ι→ℝ) (x:ι→S):Corr (F.cov t x):=
  ⟨F.gaussian _ t x,fun i=>by simp [cov,F.variance]⟩

theorem gamma_exp {z:ℝ} (p:0≤z) (k:ℕ):z^k*exp (-z)≤k.factorial:=by
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ p _)

theorem heat_far {s t R:ℝ} (u v x:S) (q:0<s) (h:1+4*R≤‖x‖)
    (a:‖u‖≤R) (b:‖v‖≤R) (n:ℕ):
    (1+‖x‖)^n*heat s t (x+u-v)≤32^(n+2)*(n+2).factorial*s^(n+2):=by
  let z:=(‖x+u-v‖^2+t^2)/(4*s)
  have p:0≤z:=by unfold z;positivity
  have l:‖x‖≤‖x+u-v‖+‖v‖+‖u‖:=calc
    _=‖(x+u-v+v)-u‖:=by simp
    _≤_:= (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have r:‖x‖≤2*‖x+u-v‖:=by linarith
  have d:1+‖x‖≤32*s*z:=by
    rw [show 32*s*z=8*(‖x+u-v‖^2+t^2) by unfold z;field_simp;ring]
    nlinarith [norm_nonneg u,sq_nonneg t]
  change _ * exp (-z)≤_
  calc
    _ ≤ (32*s*z)^(n+2)*exp (-z):=by
      gcongr
      exact (pow_le_pow_right₀ (by simp) (show n≤n+2 by omega)).trans
        (pow_le_pow_left₀ (by positivity) d (n+2))
    _ = 32^(n+2)*s^(n+2)*(z^(n+2)*exp (-z)):=by simp only [mul_pow];ring
    _ ≤ _:= (mul_le_mul_of_nonneg_left (gamma_exp p _) (by positivity)).trans_eq (by ring)


end Cluster
end UV.Conversion
