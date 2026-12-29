import UV.OpticalEndpointBundleRotor

/-! Finite bounds at exceptional frequencies, including frequency zero. The measurable majorant will always use the smaller squared cost. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping Hopping.Window Gap Magnetic

def localLimit (V:ℝ) (z:Photon):=
  sqrt (M.lineT z)+M.T/‖M.momentum z.1‖+M.T/sqrt (2*π*V)

theorem localLimit_m (V:ℝ) : Measurable (M.localLimit V) :=
  (((M.lineT_m measurable_id).sqrt).add (measurable_const.div (M.waveNumber measurable_id))).add
    measurable_const

theorem localLimit_caps (V:ℝ) (p:M.Path) (hi:M.inside p) {t:ℝ}
    (a:t∈Icc 0 M.T) (z:Photon) :
    M.trans (p.val t) z≤M.localLimit V z ∧ M.coulomb p t z≤M.localLimit V z ∧
      ‖M.harmonic V 0 t z‖≤M.localLimit V z := by
  have d:=M.ht
  have y:M.trans (p.val t) z≤sqrt (M.lineT z):=by
    apply mul_le_of_le_one_left (sqrt_nonneg _)
    have u:=(M.comparison (show p.val t∈Ioc (0:ℝ) 1 from ⟨p.property _ a,hi _ a⟩)).2.2
    exact mul_le_one₀ u (exp_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (M.width_nn _) (norm_nonneg _))))
  have l:‖M.primitive p t z‖≤M.T:=by
    unfold primitive scalarEnd intervalAmplitude
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) _)
    · simpa only [one_mul,sub_zero,abs_of_nonneg a.1] using a.2
    intro s _
    rw [norm_mul,opening_fourier_wave_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (M.width_nn _))
      (norm_nonneg _))
  have j:‖omegaRotorMark t (-z.2)‖≤M.T:=by
    unfold omegaRotorMark
    apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1)
      (fun _ _=>(normal_angular_phase_norm ..).le))
    simpa only [one_mul,sub_zero,abs_of_nonneg a.1] using a.2
  unfold localLimit
  refine ⟨y.trans (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right
    (by positivity))),?_,?_⟩
  · unfold coulomb
    split
    · positivity
    exact (div_le_div_of_nonneg_right l (norm_nonneg _)).trans
      ((le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))
  · unfold harmonic
    split
    · rw [Rotor.wave,M.clip_self a,norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
      exact (div_le_div_of_nonneg_right j (sqrt_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    rw [norm_zero]
    positivity

end Model

end UV.OpticalMoment
