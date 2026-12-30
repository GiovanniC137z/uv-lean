import UV.NormalModeGreen

/-! Construct the spectral amplitudes on the real Hilbert space underlying complex L². Pairing two translates uses exactly the inverse precision. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}


open scoped ComplexConjugate

abbrev Harmonic (d : ℕ) := Lp ℂ 2 (physicalMomentumMeasure (Normal d))
abbrev Signals (d : ℕ) := PiLp 2 (fun _ : Fin 4 => Harmonic d)

def mode (z : ℝ) (r k : Normal d) :=
  Complex.exp (-↑⟪r,k⟫*Complex.I)*((√(precision z k) : ℂ)⁻¹)

theorem mode_sq (hz : 0<z) (r k : Normal d) :
    ‖mode z r k‖^2=‖wave z (0:Normal d) k‖ := by
  have hp := precision_pos hz k
  simp [mode,wave,Complex.norm_exp,Complex.mul_re,inv_pow,Real.sq_sqrt hp.le,
    Real.norm_of_nonneg hp.le]

theorem mode_lp (hz : 0<z) (r : Normal d) :
    MemLp (mode z r) 2 (physicalMomentumMeasure (Normal d)) := by
  have hm : Continuous (mode z r) := by
    have hi : Continuous (fun k : Normal d => ((√(precision z k) : ℂ)⁻¹)) :=
      Continuous.inv₀ (by unfold precision;fun_prop) (fun k => by
        exact_mod_cast (Real.sqrt_pos.mpr (precision_pos hz k)).ne')
    exact Continuous.mul (by fun_prop) hi
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp_rw [mode_sq hz]
  exact (wave_int hz (0:Normal d)).norm

def sample (hz : 0<z) (r : Normal d) : Harmonic d := (mode_lp hz r).toLp _

theorem mode_pair (hz : 0<z) (r s k : Normal d) :
    inner ℂ (mode z r k) (mode z s k) = wave z (r-s) k := by
  have hp := precision_pos hz k
  rw [RCLike.inner_apply,mode,mode,wave,inner_sub_left]
  change _ * conj _ = _
  simp only [map_mul,map_inv₀,Complex.conj_ofReal,← Complex.exp_conj,map_neg,Complex.conj_I]
  rw [mul_mul_mul_comm,←Complex.exp_add,←sq,inv_pow,
    ← Complex.ofReal_pow,Real.sq_sqrt hp.le]
  push_cast
  ring

theorem sampled (hz : 0<z) (r s : Normal d) :
    ⟪sample hz r,sample hz s⟫=shape z (r-s)/(2*z)^d := by
  have h₀ := integral_re (wave_int hz (r-s))
  rw [inverses hz] at h₀
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (h₀.trans (Complex.ofReal_re _))
  filter_upwards [(mode_lp hz r).coeFn_toLp,(mode_lp hz s).coeFn_toLp] with k h h'
  rw [sample,sample,h,h',real_inner_eq_re_inner ℂ,mode_pair hz]

end UV.NormalCovariance
