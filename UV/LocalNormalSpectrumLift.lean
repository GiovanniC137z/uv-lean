import UV.LocalNormalSpectrumReal

/-! Embed one physical momentum space into the common space-time Hilbert space at each real time. The exponential time profile has unit norm at every momentum. -/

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

def place (M t : ℝ) (w : Space) (z : S × ℝ) :=
  (profile (dispersion M z.1) t z.2:ℂ) • w z.1

theorem place_sq (M t : ℝ) (w : Space) (k : S) (u : ℝ) :
    ‖place M t w (k,u)‖^2 = ‖w k‖^2 * (profile (dispersion M k) t u)^2 := by
  rw [place,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]

theorem place_meas (M t : ℝ) (w : Space) : Measurable (place M t w) := by
  have g : Measurable (fun z : S × ℝ => (dispersion M z.1, z.2)) :=
    (show Measurable (fun z : S × ℝ => dispersion M z.1) from by
      unfold dispersion
      fun_prop).prodMk measurable_snd
  exact (Complex.continuous_ofReal.measurable.comp ((profile_meas t).comp g)).smul
    ((Lp.stronglyMeasurable w).measurable.comp measurable_fst)

variable (m : 0 < M) (t : ℝ)
include m

theorem place_mem (w : Space) : MemLp (place M t w) 2 joint := by
  rw [memLp_two_iff_integrable_sq_norm (place_meas M t w).aestronglyMeasurable]
  apply (integrable_prod_iff ((place_meas M t w).norm.pow_const (2:ℕ)).aestronglyMeasurable).mpr
  constructor
  · refine .of_forall fun k => ?_
    simp only [place_sq,sq (profile _ _ _)]
    exact (profile_int (dispersion_pos m k) t t).const_mul _
  simp only [place_sq,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),integral_const_mul,
    profile_sq (dispersion_pos m _),mul_one]
  exact (Lp.memLp w).integrable_norm_pow (p:=2) (by decide)

def placed (m : 0 < M) (t : ℝ) (w : Space) : Ambient := (place_mem m t w).toLp _

theorem placed_ae (w : Space) : ⇑(placed m t w) =ᵐ[joint] place M t w :=
  (place_mem m t w).coeFn_toLp

theorem placed_norm (w : Space) : ‖placed m t w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Free.lp_sq,Free.lp_sq,integral_congr_ae
    ((placed_ae m t w).mono fun _ e => congrArg (fun x : ℂ => ‖x‖^2) e),
    integral_prod _ ((place_mem m t w).integrable_norm_pow (p:=2) (by decide))]
  simp only [place_sq,integral_const_mul,profile_sq (dispersion_pos m _),mul_one]

end UV.LocalNormal.Spectrum
