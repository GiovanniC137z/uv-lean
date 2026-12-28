import UV.OpticalEndpointSingletScale
import UV.OpticalEndpointSingletCovariance
import UV.OpticalEndpointFaces

/-! The normalized time-dependent scalar mark and the pointwise return to the actual bare amplitude. A factor of width is present only at the charged end. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
variable {μ : ℝ}

def normScalar (μ : ℝ) := sqrt (M.AT+π/μ)
theorem normScalar_pos (h : 0<μ) : 0<M.normScalar μ :=
  sqrt_pos.mpr (add_pos M.AT_pos (div_pos pi_pos h))

def freeScalar (μ r t : ℝ) (z : Photon) :=
  ((exp (-(M.width r*‖M.momentum z.1‖))*sqrt (M.massive μ z)):ℂ)*UV.openingFourierWave z.2 t

def scalarWave (μ r t : ℝ) (z : Photon) :=
  (M.singletAmp μ r z:ℂ)*UV.openingFourierWave z.2 t

theorem scalar_exact (μ r t : ℝ) (z : Photon) :
    M.scalarWave μ r t z=(M.pulse r:ℂ)*M.freeScalar μ r t z := by
  simp only [scalarWave,singletAmp,freeScalar,Complex.ofReal_mul,mul_assoc]

theorem scalarWave_m (μ : ℝ) :
    Measurable (fun u : ℝ × ℝ × Photon=>M.scalarWave μ u.1 u.2.1 u.2.2) := by
  have h : Measurable (fun u : ℝ × ℝ × Photon=>M.singletAmp μ u.1 u.2.2) :=
    ((M.pulse_cont.measurable.comp measurable_fst).mul
      (((M.width_meas.comp measurable_fst).mul (M.waveNumber measurable_snd.snd)).neg.exp)).mul
      (continuous_sqrt.measurable.comp ((M.massive_m μ).comp measurable_snd.snd))
  exact (Complex.measurable_ofReal.comp h).mul (wave_m measurable_snd.snd.snd measurable_snd.fst)

theorem scalarWave_c (μ : ℝ) (z : Photon) :
    Continuous (fun u : ℝ × ℝ=>M.scalarWave μ u.1 u.2 z) := by
  have h : Continuous (fun u : ℝ × ℝ=>M.singletAmp μ u.1 z) :=
    ((M.pulse_cont.comp continuous_fst).mul (continuous_exp.comp
      (((M.width_c.comp continuous_fst).mul continuous_const).neg))).mul continuous_const
  exact (Complex.continuous_ofReal.comp h).mul
    ((UV.opening_fourier_wave_continuous z.2).comp continuous_snd)

theorem scalarWave_le (h : 0<μ) (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) (t : ℝ) :
    (∫⁻ z,‖M.scalarWave μ r t z‖ₑ^2 ∂photonLaw)≤ENNReal.ofReal (M.normScalar μ^2) := by
  have a (z : Photon) : ‖M.scalarWave μ r t z‖ₑ^2=ENNReal.ofReal (M.singletAmp μ r z^2) := by
    rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),scalarWave,norm_mul,
      UV.opening_fourier_wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [a,normScalar,sq_sqrt (add_pos M.AT_pos (div_pos pi_pos h)).le]
  exact M.scalar_mass h hr

def movingScalar (h : 0<μ) : MovingPacket :=
  MovingPacket.rescale (M.scalarWave μ) (M.scalarWave_m μ) (M.scalarWave_c μ)
    (M.normScalar_pos h) (M.scalarWave_le h)

theorem scalar_restore (h : 0<μ) (r t : ℝ) (z : Photon) :
    (M.normScalar μ:ℂ)*(M.movingScalar h).value r t z=(M.pulse r:ℂ)*M.freeScalar μ r t z := by
  rw [movingScalar,MovingPacket.restore,M.scalar_exact]

theorem scalar_covariance (h : 0<μ) (r s t u : ℝ) (z : Photon) :
    M.freeScalar μ r t z*conj (M.freeScalar μ s u z)=
      ((exp (-(M.width r*‖M.momentum z.1‖))*exp (-(M.width s*‖M.momentum z.1‖))*
        M.massive μ z):ℂ)*UV.openingFourierWave z.2 t*conj (UV.openingFourierWave z.2 u) := by
  have a : (sqrt (M.massive μ z):ℂ)*(sqrt (M.massive μ z):ℂ)=(M.massive μ z:ℂ) := by
    rw [←Complex.ofReal_mul,←sq,sq_sqrt (M.massive_pos h z).le]
  simp only [freeScalar,map_mul,Complex.conj_ofReal]
  conv_rhs=>rw [←a]
  ring

end Model

end UV.OpticalMoment
