import UV.OpticalEndpointSingletStream
import UV.OpticalEndpointMask
import UV.PairDiracRepairSpaceTests

/-! A smooth scalar source can test either the elementary or the measured field. In fact a continuous slab path in spatial L² suffices. Spatial zero is retained. -/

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
open UV.FixedShell

variable {μ : ℝ} {f : ℝ→Space}

def probeFilter (measured : Bool) (r : ℝ) (k : Site) :=
  if measured then exp (-(M.width r*‖M.momentum k‖)) else 1

theorem filter_band (b : Bool) (r : ℝ) (k : Site) : M.probeFilter b r k∈Icc (0:ℝ) 1 := by
  cases b
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨exp_nonneg _,exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (M.width_nn r) (norm_nonneg _)))⟩

def spatialTest (μ : ℝ) (b : Bool) (f : ℝ→Space) (r t : ℝ) (z : Photon) :=
  history f z.1 (M.clip t) * (M.probeFilter b r z.1:ℂ) *
    (sqrt (M.massive μ z):ℂ)*UV.openingFourierWave z.2 t

theorem test_at (μ : ℝ) (b : Bool) (f : ℝ→Space) (r : ℝ) {t : ℝ}
    (ht : t∈Icc 0 M.T) (z : Photon) :
    M.spatialTest μ b f r t z =
      UnitAddTorus.mFourierCoeff (f t) z.1 * (M.probeFilter b r z.1:ℂ) *
        (sqrt (M.massive μ z):ℂ)*UV.openingFourierWave z.2 t := by
  rw [spatialTest,clip_self M ht,←sampled_value]
  rfl

theorem test_m (μ : ℝ) (b : Bool) (hf : Continuous f) :
    Measurable (fun u : ℝ × ℝ × Photon=>M.spatialTest μ b f u.1 u.2.1 u.2.2) := by
  have s : Measurable (Function.uncurry (history f)) :=
    measurable_from_prod_countable_right fun k=>(history_cont hf k).measurable
  have m : Measurable (fun u : ℝ × ℝ × Photon=>M.probeFilter b u.1 u.2.2.1) := by
    cases b
    · exact measurable_const
    · exact (((M.width_meas.comp measurable_fst).mul (M.waveNumber measurable_snd.snd)).neg.exp)
  exact (((s.comp (measurable_snd.snd.fst.prodMk (M.clip_m.comp measurable_snd.fst))).mul
    (Complex.measurable_ofReal.comp m)).mul (Complex.measurable_ofReal.comp
      (continuous_sqrt.measurable.comp ((M.massive_m μ).comp measurable_snd.snd)))).mul
    (wave_m measurable_snd.snd.snd measurable_snd.fst)

theorem test_c (μ : ℝ) (b : Bool) (hf : Continuous f) (z : Photon) :
    Continuous (fun u : ℝ × ℝ=>M.spatialTest μ b f u.1 u.2 z) := by
  have a : Continuous M.clip:=continuous_const.min (continuous_const.max continuous_id)
  have c : Continuous (fun u : ℝ × ℝ=>M.probeFilter b u.1 z.1) := by
    cases b
    · exact continuous_const
    · exact continuous_exp.comp (((M.width_c.comp continuous_fst).mul continuous_const).neg)
  exact ((((history_cont hf z.1).comp (a.comp continuous_snd)).mul
    (Complex.continuous_ofReal.comp c)).mul continuous_const).mul
      ((UV.opening_fourier_wave_continuous z.2).comp continuous_snd)

theorem test_site (h : 0<μ) (b : Bool) (f : ℝ→Space) (r t : ℝ) (z : Photon) :
    ‖M.spatialTest μ b f r t z‖ₑ^2 ≤
      ENNReal.ofReal (‖history f z.1 (M.clip t)‖^2)*ENNReal.ofReal (oppositeShellKernel μ z.2) := by
  have v:=M.filter_band b r z.1
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _),
    ←ENNReal.ofReal_mul (sq_nonneg _),spatialTest,norm_mul,UV.opening_fourier_wave_norm,
    mul_one,norm_mul,Complex.norm_real (sqrt _),Real.norm_of_nonneg (sqrt_nonneg _),
    mul_pow,sq_sqrt (M.massive_pos h z).le]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul _ _ (M.massive_pos h z).le (sq_nonneg _)
  · apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg v.1]
    exact mul_le_of_le_one_right (norm_nonneg _) v.2
  · exact inv_anti₀ (by positivity : 0<z.2^2+μ^2)
      (add_le_add_right (le_add_of_nonneg_right (sq_nonneg _)) _)

end Model

end UV.OpticalMoment
