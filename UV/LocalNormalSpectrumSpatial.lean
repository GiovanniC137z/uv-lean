import UV.LocalNormalSpectrumRepresentation

/-! Actual one-particle packet in spatial momentum coordinates. Spatial translation is a unitary phase. The transfer between two reads keeps the positive normal dispersion. -/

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

def mode (M : ℝ) (h : S → ℝ) (x k : S) := osc k (-x) * (√(density M h k):ℂ)

theorem mode_product (M : ℝ) (h : S → ℝ) (x y k : S) :
    ⟪mode M h x k, mode M h y k⟫ = osc k (x-y) * (density M h k:ℂ) := by
  rw [RCLike.inner_apply,mode,mode,map_mul,Complex.conj_ofReal,osc_minus k x,
    starRingEnd_self_apply,sub_eq_add_neg,osc_plus]
  have e : ((√(density M h k)):ℂ)^2 = (density M h k:ℂ) := by
    exact_mod_cast Real.sq_sqrt (density_nn M h k)
  linear_combination osc k x * osc k (-y) * e

theorem mode_sq (M : ℝ) (h : S → ℝ) (x k : S) : ‖mode M h x k‖^2 = density M h k := by
  rw [mode,norm_mul,osc_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (density_nn _ _ _)]

theorem mode_meas (H : Packet h) (M : ℝ) (x : S) : Measurable (mode M h x) := by
  have c := H.hat_cont
  unfold mode osc phase density dispersion
  fun_prop

theorem mode_mem (H : Packet h) (m : 0 < M) (x : S) : MemLp (mode M h x) 2 mom := by
  rw [memLp_two_iff_integrable_sq_norm (mode_meas H M x).aestronglyMeasurable]
  simp only [mode_sq]
  exact density_int m H

abbrev Space := Lp ℂ 2 mom

def state (H : Packet h) (m : 0 < M) (x : S) : Space := (mode_mem H m x).toLp _

theorem transfer (H : Packet h) (m : 0 < M) (t : ℝ) (x y : S) :
    (massive M h t (x-y):ℂ) =
      ∫ k, ⟪state H m x k, (exp (-dispersion M k*|t|):ℂ) • state H m y k⟫ ∂mom := by
  rw [mass_shell H m]
  apply integral_congr_ae
  filter_upwards [(mode_mem H m x).coeFn_toLp, (mode_mem H m y).coeFn_toLp] with k hx hy
  rw [state,state,hx,hy,inner_smul_right,mode_product,propagator,Complex.ofReal_mul]
  ring

theorem equal_time (H : Packet h) (m : 0 < M) (x y : S) :
    ⟪state H m x, state H m y⟫ = (massive M h 0 (x-y):ℂ) := by
  rw [L2.inner_def,transfer H m]
  simp only [abs_zero,mul_zero,exp_zero,Complex.ofReal_one,one_smul]

end UV.LocalNormal.Spectrum
