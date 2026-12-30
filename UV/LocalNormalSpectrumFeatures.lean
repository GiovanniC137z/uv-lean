import UV.LocalNormalSpectrumSpatial
import UV.LocalNormalSpectrumProfile

/-! Factor the full space-time covariance as inner products on one Hilbert space. Every time and point uses the same momentum and time coordinates. -/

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

abbrev joint := mom.prod (volume : Measure ℝ)
abbrev Ambient := Lp ℂ 2 joint

def feature (h : S → ℝ) (M t : ℝ) (x : S) (z : S × ℝ) :=
  (profile (dispersion M z.1) t z.2:ℂ) • mode M h x z.1

theorem feature_meas (H : Packet h) (M t : ℝ) (x : S) : Measurable (feature h M t x) := by
  have g : Measurable (fun z : S × ℝ => (dispersion M z.1, z.2)) :=
    (show Measurable (fun z : S × ℝ => dispersion M z.1) from by
      unfold dispersion
      fun_prop).prodMk measurable_snd
  exact (Complex.continuous_ofReal.measurable.comp ((profile_meas t).comp g)).smul
    ((mode_meas H M x).comp measurable_fst)

theorem feature_sq (M t : ℝ) (h : S → ℝ) (x k : S) (r : ℝ) :
    ‖feature h M t x (k,r)‖^2 = density M h k * (profile (dispersion M k) t r)^2 := by
  rw [feature,norm_smul,mul_pow,mode_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]

theorem feature_mem (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) :
    MemLp (feature h M t x) 2 joint := by
  have a : AEStronglyMeasurable (feature h M t x) joint := (feature_meas H M t x).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm a]
  apply (integrable_prod_iff ((feature_meas H M t x).norm.pow_const (2:ℕ)).aestronglyMeasurable).mpr
  constructor
  · refine .of_forall fun k => ?_
    simp only [feature_sq,sq (profile _ _ _)]
    exact (profile_int (dispersion_pos m k) t t).const_mul _
  simp only [feature_sq,Real.norm_of_nonneg (mul_nonneg (density_nn _ _ _) (sq_nonneg _)),integral_const_mul,
    profile_sq (dispersion_pos m _),mul_one]
  exact density_int m H

def point (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) : Ambient :=
  (feature_mem H m t x).toLp _

theorem slice (m : 0 < M) (h : S → ℝ) (t u : ℝ) (x y k : S) :
    (∫ r : ℝ, ⟪feature h M t x (k,r),feature h M u y (k,r)⟫) =
      osc k (x-y) * (propagator M (t-u) h k:ℂ) := by
  have e (r : ℝ) : ⟪feature h M t x (k,r),feature h M u y (k,r)⟫ =
      (↑(profile (dispersion M k) t r * profile (dispersion M k) u r):ℂ) *
        (osc k (x-y) * (density M h k:ℂ)) := by
    rw [feature,feature,inner_smul_left,inner_smul_right,Complex.conj_ofReal,mode_product,
      Complex.ofReal_mul,mul_assoc]
  rw [integral_congr_ae (.of_forall e),integral_mul_const,integral_complex_ofReal,
    profile_gram (dispersion_pos m k),propagator,Complex.ofReal_mul]
  ring

end UV.LocalNormal.Spectrum
