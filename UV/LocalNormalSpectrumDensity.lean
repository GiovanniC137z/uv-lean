import UV.LocalNormalSpectrumGaussian
import UV.LocalNormalSpectrumPacket

/-! Joint integrability of the exact proper-time multiplier. The positive mass controls all spatial frequencies, including zero. The packet enters twice. -/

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

def dispersion (M : ℝ) (k : S) := √(M^2+‖k‖^2)

theorem dispersion_ge (m : 0 < M) (k : S) : M ≤ dispersion M k := by
  simpa only [sqrt_sq m.le] using sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖k‖) :
    M^2 ≤ M^2 + ‖k‖^2)

theorem dispersion_pos (m : 0 < M) (k : S) : 0 < dispersion M k := m.trans_le (dispersion_ge m k)

def density (M : ℝ) (h : S → ℝ) (k : S) := ‖hat h k‖^2 / (2*dispersion M k)

theorem density_nn (M : ℝ) (h : S → ℝ) (k : S) : 0 ≤ density M h k := by
  unfold density dispersion
  positivity

theorem density_int (m : 0 < M) (H : Packet h) : Integrable (density M h) mom := by
  have a := H.hat_cont
  refine (H.square_int.div_const (2*M)).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold density dispersion
    fun_prop)
    (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (density_nn _ _ _)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (dispersion_ge m k) zero_le_two)

theorem factor (M s t : ℝ) (k : S) :
    weight (dispersion M k) t s = weight M t s * gaussian s k := by
  rw [weight,weight,dispersion,gaussian,sq_sqrt (by positivity),div_mul_eq_mul_div,←exp_add]
  ring_nf

def mixed (h : S → ℝ) (M t : ℝ) (x : S) (s : ℝ) (k : S) :=
  osc k x * (↑(weight (dispersion M k) t s * ‖hat h k‖^2):ℂ)

theorem mixed_int (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) :
    Integrable (Function.uncurry (mixed h M t x)) ((R).prod mom) := by
  have a := H.hat_cont
  have meas : Measurable (Function.uncurry (mixed h M t x)) := by
    unfold Function.uncurry mixed weight dispersion osc phase
    fun_prop
  refine ((weight_int m t).mul_prod H.square_int).mono' meas.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=mom)).ae
    (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioi (a:=0)))] with z hz
  · change 0 < z.1 at hz
    simp only [Function.uncurry,mixed,norm_mul,osc_norm,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (weight_pos _ _ hz).le (sq_nonneg _))]
    rw [factor]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (weight_pos _ _ hz).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sq_nonneg _)

end UV.LocalNormal.Spectrum
