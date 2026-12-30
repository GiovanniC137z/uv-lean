import UV.LocalNormalSpectrumSchwinger

/-! The exact physical Fourier constant for the three spatial dimensions, with the proper time kept common to the spatial factors and the time separation. -/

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

def scale (s : ℝ) := ((2*π)^3)⁻¹ * (π/s)^(3/2:ℝ)

def gaussian (s : ℝ) (k : S) := exp (-(s*‖k‖^2))

theorem gaussian_int (hs : 0 < s) : Integrable (gaussian s) mom := by
  have hi := UV.integrable_real_degree_gaussian (μ:=mom) hs (show (0:ℝ) ≤ 0 from le_rfl)
  refine hi.mono' (by unfold gaussian; fun_prop) (.of_forall fun k => ?_)
  rw [gaussian, Real.norm_of_nonneg (exp_pos _).le]
  exact le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right (by positivity))

theorem gaussian_back (hs : 0 < s) (x : S) :
    (∫ k, osc k x*(gaussian s k:ℂ) ∂mom) =
      (↑(scale s * exp (-(‖x‖^2/(4*s)))):ℂ) := by
  have e (k : S) : osc k x*(gaussian s k:ℂ) =
      Complex.exp (-(s:ℂ)*(‖k‖:ℂ)^2+Complex.I*inner ℝ x k) := by
    rw [osc,phase,real_inner_comm k,gaussian,Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    push_cast
    ring
  have d : Module.finrank ℝ S = 3 := by simp [Spatial,finrank_euclideanSpace]
  simp only [e,mom,physicalMomentumMeasure,scaledMomentumMeasure,d,integral_smul_measure]
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b:=(s:ℂ)) (by simpa using hs),
    d,Complex.I_sq,scale,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_exp,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  ring_nf

theorem combined (hs : 0 < s) (M t : ℝ) :
    weight M t s * scale s =
      (16*π^2)⁻¹ * (exp (-(M^2)*s)/s^2 * exp (-(t^2/(4*s)))) := by
  have g : (π/s)^(3/2:ℝ) = π/s * (√π/√s) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,rpow_add (by positivity),rpow_one,
      ←Real.sqrt_eq_rpow,Real.sqrt_div pi_pos.le]
  rw [scale,g,weight,neg_add,exp_add,neg_mul]
  have e := Real.sq_sqrt hs.le
  field_simp
  ring_nf
  rw [e]

end UV.LocalNormal.Spectrum
