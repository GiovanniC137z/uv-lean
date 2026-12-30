import UV.MovingSeamMaxComplexWidth
import UV.MovingIntervalFourier

/-! Use the existing positive-phase Fourier convention. The derivative acts on the deterministic weight alone. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {b ν d : ℝ} {N : ℕ}

def phaseRate (ν : ℝ) : ℂ := (ν:ℂ)*Complex.I

theorem phase_derivative (ν t : ℝ) :
    HasDerivAt (UV.openingFourierWave ν) (phaseRate ν * UV.openingFourierWave ν t) t := by
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_mul (ν:ℂ))
  have hh := (hd.mul_const Complex.I).cexp
  rw [mul_comm]
  simpa only [UV.openingFourierWave,phaseRate,Function.comp_def,Complex.ofRealCLM_apply,
    Complex.ofReal_one,mul_one] using hh

def phase (T ν : ℝ) : CWeight T where
  h := UV.openingFourierWave ν
  d t := phaseRate ν * UV.openingFourierWave ν t
  diff := phase_derivative ν
  smooth := continuous_const.mul (UV.opening_fourier_wave_continuous _)
  bound t _ := (UV.opening_fourier_wave_norm ν t).le

def transform (ν : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  intervalAmplitude 0 t (fun r => (u r:ℂ)) ν

theorem transform_c (ν : ℝ) {u : ℝ → ℝ} (hc : Continuous u) : Continuous (transform ν u) :=
  intervalIntegral.continuous_primitive (fun x y =>
    ((Complex.continuous_ofReal.comp hc).mul (UV.opening_fourier_wave_continuous ν)).intervalIntegrable x y) 0

theorem transform_sub (ν : ℝ) {u : ℝ → ℝ} (hc : Continuous u) (x y : ℝ) :
    transform ν u y - transform ν u x = intervalAmplitude x y (fun r => (u r:ℂ)) ν := by
  have h : Continuous (fun r => (u r:ℂ)*UV.openingFourierWave ν r) :=
    (Complex.continuous_ofReal.comp hc).mul (UV.opening_fourier_wave_continuous ν)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ:=volume) 0 x) (h.intervalIntegrable x y)
  exact sub_eq_of_eq_add' he.symm

theorem transform_parts (T ν : ℝ) {u : ℝ → ℝ} (hc : Continuous u) (x y : ℝ) :
    phaseRate ν * intervalAmplitude x y (fun r => (u r:ℂ)) ν =
    UV.openingFourierWave ν y * (u y:ℂ) - UV.openingFourierWave ν x * (u x:ℂ) -
      ((phase T ν).against u y - (phase T ν).against u x) := by
  rw [(phase T ν).increment hc]
  dsimp only [phase]
  rw [sub_sub_cancel,intervalAmplitude,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

end UV.MovingChargedDepth.Maximal
