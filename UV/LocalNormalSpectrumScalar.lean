import UV.LocalNormalSpectrumLogarithm

/-! Exact Gaussian quadratic moment for a scalar mode, then for all finite products, including zero variances. -/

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
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}

theorem scalar_price {ε w : ℝ} (u : 4*ε*w ≤ 1) :
    (∫ x : ℝ, exp (ε*w*x^2) ∂gaussianReal 0 1) = exp (price ε w) := by
  have h : 0 < 1-2*ε*w := by linarith
  have a (x : ℝ) :
      gaussianPDFReal 0 1 x • exp (ε*w*x^2) =
      (√(2*π))⁻¹ * exp (-((1-2*ε*w)/2)*x^2) := by
    rw [gaussianPDFReal_def,smul_eq_mul,NNReal.coe_one,mul_one,mul_one,
      mul_assoc,←exp_add]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [a]
  rw [integral_const_mul,integral_gaussian,
    show π / ((1-2*ε*w)/2) = 2*π / (1-2*ε*w) by rw [div_div_eq_mul_div,mul_comm π], sqrt_div (by positivity),
    ←mul_div_assoc,inv_mul_cancel₀ (by positivity),one_div,
    price,show -(1/2:ℝ)*log (1-2*ε*w) = -log √(1-2*ε*w) by rw [log_sqrt h.le];ring,
    exp_neg,exp_log (by positivity)]

variable [Fintype J]
theorem finite_price {ε : ℝ} (w : J → ℝ) (u : ∀ j, 4*ε*w j ≤ 1) :
    (∫ x, exp (ε*∑ j, w j*(x j)^2) ∂iid J) = exp (∑ j, price ε (w j)) := by
  simp_rw [Finset.mul_sum,←mul_assoc ε,Real.exp_sum]
  rw [iid,integral_fintype_prod_eq_prod (fun j x => exp (ε*w j*x^2))]
  exact Finset.prod_congr rfl fun j _ => scalar_price (u j)

end UV.LocalNormal.Spectrum
