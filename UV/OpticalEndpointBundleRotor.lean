import UV.OpticalEndpointBundlePathRate
import UV.OpticalEndpointRotorPacket

/-! Constant spatial photons use exactly the Fourier transform of a Brownian interval. The dyadic time majorant works for their whole range of endpoints. -/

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

def flatWindow : Window.Data M.T where
  f:=fun _=>1
  c:=continuous_const
  B:=1
  b:=fun _=>by simp
  modSq:=by intro n t _;simp only [Window.diff,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)];positivity

theorem flat_transform (t ν:ℝ) :
    omegaRotorMark t (-ν)=intervalAmplitude 0 t M.flatWindow.f ν := by
  apply intervalIntegral.integral_congr
  intro s _
  simp only [normalAngularPhase,flatWindow,one_mul,openingFourierWave,Complex.ofReal_neg]
  congr 1
  ring

def rotationCover (V:ℝ) (z:Photon):ℝ≥0∞ :=
  if z.1=0 then covers M.flatWindow 0 z.2 * ENNReal.ofReal ((2*π*V)⁻¹) else 0

theorem rotation_m (V:ℝ) : Measurable (M.rotationCover V) :=
  Measurable.ite (measurable_fst (measurableSet_singleton 0))
    (((covers_m M.flatWindow 0).comp measurable_snd).mul measurable_const) measurable_const

theorem rotation_bound {V:ℝ} (v:0<V) (t:ℝ) (z:Photon) :
    ENNReal.ofReal (‖M.harmonic V 0 t z‖^2)≤M.rotationCover V z := by
  by_cases k:z.1=0
  · rw [harmonic,if_pos k,Rotor.wave,M.flat_transform,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (sqrt_nonneg _),div_pow,sq_sqrt (by positivity),div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _),rotationCover,if_pos k]
    exact mul_le_mul' (cover_estimate M.ht M.flatWindow 0 (M.clip_in _) _) le_rfl
  simp [harmonic,rotationCover,k]

def rotationRate (V:ℝ) := highC*M.T*(2*π*V)⁻¹

theorem rotation_cost (V:ℝ) :
    (∫⁻ z,M.rotationCover V z ∂photonLaw)≤ENNReal.ofReal (M.rotationRate V) := by
  rw [lintegral_prod _ (M.rotation_m V).aemeasurable,lintegral_count,
    tsum_eq_single 0 (fun k hk=>by simp [rotationCover,hk])]
  simp only [rotationCover,ite_true]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,rotationRate,ENNReal.ofReal_mul
    (mul_nonneg high_nn M.ht.le)]
  exact mul_le_mul' (by simpa only [flatWindow,Nat.cast_zero,zero_pow (by decide : (2:ℕ)≠0),
    one_pow,pow_zero,mul_zero,zero_mul,zero_add,mul_one] using covers_cost M.ht M.flatWindow 0) le_rfl

end Model

end UV.OpticalMoment
