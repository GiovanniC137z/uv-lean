import UV.LocalNormalSpectrumPacket

/-! An explicit real Hilbert representation of the temporal mass-shell factor. It also handles coincident sampling times. -/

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

def profile (a t : ℝ) := (Iic t).indicator (fun y : ℝ => √(2*a) * exp (a*(y-t)))

theorem profile_meas (t : ℝ) : Measurable (Function.uncurry (fun a => profile a t)) := by
  have e : Function.uncurry (fun a => profile a t) =
      {z : ℝ × ℝ | z.2 ≤ t}.indicator (fun z => √(2*z.1) * exp (z.1*(z.2-t))) := by
    funext z
    by_cases h : z.2 ≤ t <;> simp [Function.uncurry,profile,h]
  rw [e]
  exact Measurable.indicator (by fun_prop) (measurableSet_le measurable_snd measurable_const)

theorem profile_pair {a : ℝ} (ha : 0 < a) (t u y : ℝ) :
    profile a t y * profile a u y = (2*a * exp (-a*(t+u))) *
      (Iic (min t u)).indicator (fun v => exp (2*a*v)) y := by
  by_cases ht : y ≤ t
  · by_cases hu : y ≤ u
    · rw [profile,profile,indicator_of_mem (show y ∈ Iic t from ht),
        indicator_of_mem (show y ∈ Iic u from hu),
        indicator_of_mem (show y ∈ Iic (min t u) from le_min ht hu)]
      rw [mul_mul_mul_comm,←sq,sq_sqrt (by positivity),←exp_add,mul_assoc (2*a),←exp_add]
      ring_nf
    simp [profile,ht,hu]
  simp [profile,ht]

theorem profile_gram {a : ℝ} (ha : 0 < a) (t u : ℝ) :
    (∫ y : ℝ, profile a t y * profile a u y) = exp (-a*|t-u|) := by
  simp_rw [profile_pair ha t u]
  rw [integral_const_mul,integral_indicator measurableSet_Iic,integral_exp_mul_Iic (by positivity)]
  have e : -a*(t+u)+2*a*min t u = -a*|t-u| := by
    rcases le_total t u with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [←e,exp_add]
  field_simp

theorem profile_sq {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ y : ℝ, profile a t y ^ 2) = 1 := by
  simpa only [sq,sub_self,abs_zero,mul_zero,exp_zero] using profile_gram ha t t

theorem profile_int {a : ℝ} (ha : 0 < a) (t u : ℝ) :
    Integrable (fun y : ℝ => profile a t y * profile a u y) :=
  Integrable.of_integral_ne_zero (by rw [profile_gram ha]; positivity)

end UV.LocalNormal.Spectrum
