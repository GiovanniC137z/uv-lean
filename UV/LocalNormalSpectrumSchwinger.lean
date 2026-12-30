import UV.LocalNormalFrame
import UV.MagneticConversionParseval
import UV.ContinueTwoBandFourier
import UV.Subordination

/-! Exact proper-time integral of the massive time covariance for the spatial Fourier transform, including coincident times. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

def weight (u t s : ℝ) := exp (-(u^2*s + t^2/(4*s))) / (2*√π*√s)

theorem weight_pos (u t : ℝ) (p : 0 < s) : 0 < weight u t s := by
  unfold weight
  positivity

theorem rescale {u x : ℝ} (a : 0 < u) (b : 0 < x) (t : ℝ) :
    (|(2:ℝ)| * x^((2:ℝ)-1)) • weight u t (x^(2:ℝ)) =
      (√π)⁻¹ * subordinationGaussian (u*|t|/2) (u*x) := by
  rw [show (2:ℝ)-1=1 by norm_num, Real.rpow_one,Real.rpow_two,smul_eq_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),weight,sqrt_sq b.le,subordinationGaussian]
  rw [show (u*x)^2+(u*|t|/2)^2/(u*x)^2=u^2*x^2+t^2/(4*x^2) by
    rw [div_pow,mul_pow u (|t|),sq_abs]
    field_simp
    ring]
  field_simp

theorem schwinger {u : ℝ} (a : 0 < u) (t : ℝ) :
    (∫ s, weight u t s ∂R) = exp (-u*|t|)/(2*u) := by
  rw [←integral_comp_rpow_Ioi (weight u t) (p:=2) (by norm_num)]
  have k : (∫ x in Ioi (0:ℝ), (|(2:ℝ)| * x^((2:ℝ)-1)) • weight u t (x^(2:ℝ))) =
      ∫ x in Ioi (0:ℝ), (√π)⁻¹ * subordinationGaussian (u*|t|/2) (u*x) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ h => rescale a h t)
  rw [k,integral_const_mul,integral_comp_mul_left_Ioi _ 0 a,mul_zero,
    subordinationGaussian_integral (by positivity),smul_eq_mul,
    show -(2*(u*|t|/2)) = -u*|t| by ring]
  field_simp

theorem weight_int {u : ℝ} (a : 0 < u) (t : ℝ) : Integrable (weight u t) R :=
  Integrable.of_integral_ne_zero (by rw [schwinger a]; positivity)

end UV.LocalNormal.Spectrum
