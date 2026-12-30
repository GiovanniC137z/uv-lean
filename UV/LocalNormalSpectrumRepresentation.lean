import UV.LocalNormalSpectrumDensity
import UV.LocalNormalSpectrumLink

/-! Representation of the actual Schwinger kernel in the spatial Fourier basis of the massive normal field. The time variable remains Euclidean. -/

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

theorem split_time (h : S → ℝ) (s t : ℝ) (x : S) :
    smooth h s t x = exp (-(t^2/(4*s))) * smooth h s 0 x := by
  rw [smooth,smooth,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [heat,add_div,neg_add,exp_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_div,neg_zero,exp_zero]
  ring

theorem mixed_space (H : Packet h) (hs : 0 < s) (M t : ℝ) (x : S) :
    (∫ k, mixed h M t x s k ∂mom) =
      Complex.ofReal ((16*π^2)⁻¹ * (exp (-(M^2)*s)/s^2 * smooth h s t x)) := by
  have he (k : S) : mixed h M t x s k = (weight M t s:ℂ) *
      (osc k x * (↑(gaussian s k * ‖hat h k‖^2):ℂ)) := by
    rw [mixed,factor]
    simp only [Complex.ofReal_mul]
    ring
  simp only [he,integral_const_mul,transform H hs,←Complex.ofReal_mul]
  rw [←mul_assoc,combined hs,split_time h s t]
  congr 1
  ring

def propagator (M t : ℝ) (h : S → ℝ) (k : S) := density M h k * exp (-dispersion M k*|t|)

theorem mixed_time (m : 0 < M) (t : ℝ) (x k : S) (h : S → ℝ) :
    (∫ s, mixed h M t x s k ∂R) = osc k x * (propagator M t h k:ℂ) := by
  simp only [mixed,integral_const_mul,integral_complex_ofReal,integral_mul_const,
    schwinger (dispersion_pos m k),propagator,density]
  push_cast
  ring

theorem mass_shell (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) :
    (massive M h t x:ℂ) = ∫ k, osc k x * (propagator M t h k:ℂ) ∂mom := by
  simp_rw [←mixed_time m]
  rw [←integral_integral_swap (mixed_int H m t x),massive,←integral_const_mul,
    ←integral_complex_ofReal]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
    (mixed_space H hs M t x).symm)

theorem time_cost (m : 0 < M) (k : S) (t : ℝ) :
    exp (-dispersion M k*|t|) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (dispersion_pos m k).le) (abs_nonneg _))

theorem prop_int (H : Packet h) (m : 0 < M) (t : ℝ) :
    Integrable (propagator M t h) mom := by
  have a := H.hat_cont
  refine (density_int m H).mono' (Measurable.aestronglyMeasurable (by
    unfold propagator density dispersion
    fun_prop)) (.of_forall fun k => ?_)
  rw [propagator,Real.norm_of_nonneg (mul_nonneg (density_nn _ _ _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (density_nn _ _ _) (time_cost m k t)

theorem spectral_variance (H : Packet h) (m : 0 < M) :
    massive M h 0 0 = ∫ k, density M h k ∂mom := by
  apply Complex.ofReal_injective
  rw [mass_shell H m]
  simp only [propagator,osc,inner_zero_right,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul,abs_zero,mul_zero,exp_zero,mul_one,integral_complex_ofReal]

end UV.LocalNormal.Spectrum
