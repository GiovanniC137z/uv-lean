import UV.MovingSeamTrace
import UV.ContinueTwoBandFourierCycles

/-! The two angular carrier variables of a bounded time kernel. Time runs over the physical interval with no periodic identification. Each external angular frequency runs over ℝ. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

abbrev Edge := SlabKernel.Bounded ℝ
abbrev spanTime (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

theorem time_mass {T : ℝ} (hT : 0≤T) : (spanTime T).real univ = T := by
  simp [spanTime,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hT]

def headWave (T : ℝ) (A : Edge) (u y : ℝ) :=
  ∫ x,A.val x y * openingFourierWave u x ∂spanTime T
def tailWave (T : ℝ) (A : Edge) (v x : ℝ) :=
  ∫ y,A.val x y * openingFourierWave (-v) y ∂spanTime T
def port (T : ℝ) (A : Edge) (u v : ℝ) :=
  ∫ y,headWave T A u y * openingFourierWave (-v) y ∂spanTime T

theorem wave_meas : Measurable (fun z : ℝ × ℝ => openingFourierWave z.1 z.2) := by
  unfold openingFourierWave
  fun_prop

theorem head_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => headWave T A z.1 z.2) :=
  ((A.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
    (wave_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem tail_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => tailWave T A z.1 z.2) :=
  ((A.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
    (wave_meas.comp ((measurable_fst.comp measurable_fst).neg.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem port_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => port T A z.1 z.2) :=
  (((head_meas T A).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (wave_meas.comp ((measurable_snd.comp measurable_fst).neg.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem head_bound {T : ℝ} (hT : 0≤T) (A : Edge) (u y : ℝ) :
    ‖headWave T A u y‖ ≤ A.bound*T := by
  conv_rhs => rw [←time_mass hT]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun x => by rw [norm_mul,opening_fourier_wave_norm,mul_one]; exact A.bounded _ _

theorem tail_bound {T : ℝ} (hT : 0≤T) (A : Edge) (v x : ℝ) :
    ‖tailWave T A v x‖ ≤ A.bound*T := by
  conv_rhs => rw [←time_mass hT]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun y => by rw [norm_mul,opening_fourier_wave_norm,mul_one]; exact A.bounded _ _

theorem port_swap (T : ℝ) (A : Edge) (u v : ℝ) :
    port T A u v = ∫ x,tailWave T A v x * openingFourierWave u x ∂spanTime T := by
  let μ := spanTime T
  have hi : Integrable (fun z : ℝ × ℝ =>
      A.val z.2 z.1 * openingFourierWave u z.2 * openingFourierWave (-v) z.1) (μ.prod μ) := by
    refine Integrable.of_bound ?_ A.bound (ae_of_all _ fun z => ?_)
    · exact (((A.measurable.comp measurable_swap).mul
        ((opening_fourier_wave_continuous u).measurable.comp measurable_snd)).mul
        ((opening_fourier_wave_continuous (-v)).measurable.comp measurable_fst)).aestronglyMeasurable
    · simp only [norm_mul,opening_fourier_wave_norm,mul_one]
      exact A.bounded _ _
  simp only [port,headWave,tailWave,←integral_mul_const]
  rw [integral_integral_swap hi]
  simp only [mul_right_comm (A.val _ _) (openingFourierWave u _)]

end UV.FixedShell
