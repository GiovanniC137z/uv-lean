import UV.ZeroShellWave
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Radial form of a normalized two-body packet and its everywhere continuous mass density. The variable here is the internal invariant mass square. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real

def waveRad (L r : ℝ) := (∫ t in Ioc (0:ℝ) 1,density ((L*r)^2) t) / √(profileNorm L)

theorem wave_norm (L : ℝ) (k : Spatial) : waveRad L ‖k‖ = singleWave L k := rfl

theorem wave_cont (L : ℝ) : Continuous (waveRad L) := by
  unfold waveRad
  apply Continuous.div_const
  apply continuous_of_dominated (bound:=fun _ => (5:ℝ))
  · intro r
    exact (show Continuous (density ((L*r)^2)) by
      unfold density;fun_prop (disch:=norm_num)).aestronglyMeasurable
  · intro r
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := ht.1
    have he : exp (-((L*r)^2)*t^((2:ℝ)/3)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hf : t^4≤1 := pow_le_one₀ h.le ht.2
    rw [density,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) he).trans (by linarith)
  · exact integrableOn_const (by simp)
  · filter_upwards with t
    unfold density
    fun_prop

def radius (m s : ℝ) := √(s/4-m^2)

def surface : ℝ := 3 * volume.real (Metric.ball (0:Spatial) 1)

theorem surface_pos : 0 < surface := by
  have h : 0 < volume.real (Metric.ball (0:Spatial) 1) :=
    by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
        (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          ((isCompact_closedBall (0:Spatial) 1).measure_lt_top)).ne
  exact mul_pos (by norm_num) h

def massDensity (L m w s : ℝ) :=
  w * surface * (radius m s / 8) * waveRad L (radius m s)^2

theorem density_cont (L m w : ℝ) : Continuous (massDensity L m w) := by
  have hr : Continuous (radius m) := by unfold radius;fun_prop
  unfold massDensity
  exact (continuous_const.mul (hr.div_const _)).mul (((wave_cont L).comp hr).pow 2)

theorem density_zero {m s : ℝ} (h : s≤4*m^2) (L w : ℝ) :
    massDensity L m w s=0 := by
  simp [massDensity,radius,sqrt_eq_zero_of_nonpos (show s/4-m^2≤0 by linarith)]

end UV.MassShell