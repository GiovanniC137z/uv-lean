import UV.RelativisticFlightShade

/-! The same measured optical height on both the occupation and jump readout. The interval may be empty or cut back to a single instant. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial

def sampleAt (P:M.Path) (z:Photon) (t:ℝ):=
  (exp (-(M.aperture P t)*‖M.momentum z.1‖):ℂ)*UV.openingFourierWave z.2 t
def gateAt (P:M.Path) (s u:ℝ) (z:Photon):ℝ→ℂ:=(Ioc s u).indicator (M.sampleAt P z)
def scaledAt (P:M.Path) (s u:ℝ) (z:Photon) (x:Visit):=
  (exp (M.shade P*‖M.momentum z.1‖):ℂ)*M.gateAt P s u z x.1

variable {Y:Type*} [MeasurableSpace Y] {p:Y→M.Path} {t s u:Y→ℝ} {z:Y→Photon}
theorem flightSample_m (a:Measurable p) (b:Measurable t) (c:Measurable z):
    Measurable (fun y=>M.sampleAt (p y) (z y) (t y)):=
  (Complex.continuous_ofReal.measurable.comp
    (((M.width_meas.comp (M.eval_m a b)).neg.mul (M.waveNumber c)).exp)).mul (wave_m c.snd b)
theorem gateAt_m (a:Measurable p) (b:Measurable t) (c:Measurable z) (d:Measurable s)
    (e:Measurable u):Measurable (fun y=>M.gateAt (p y) (s y) (u y) (z y) (t y)):=
  Measurable.ite ((measurableSet_lt d b).inter (measurableSet_le b e))
    (M.flightSample_m a b c) measurable_const

variable (P:M.Path) (s u:ℝ) (z:Photon)
theorem scaledAt_m:Measurable (M.scaledAt P s u z):=
  ((M.gateAt_m (p:=fun _ : Visit=>P) measurable_const measurable_fst
    (z:=fun _=>z) measurable_const (s:=fun _=>s) measurable_const (u:=fun _=>u)
    measurable_const)).const_mul _

theorem flightSample_norm (t:ℝ):
    ‖M.sampleAt P z t‖=exp (-(M.aperture P t)*‖M.momentum z.1‖):=by
  rw [sampleAt,norm_mul,opening_fourier_wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (exp_nonneg _)]
theorem flightSample_unit (t:ℝ):‖M.sampleAt P z t‖≤1:=by
  rw [M.flightSample_norm,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (M.width_nn _)) (norm_nonneg _)
theorem gateAt_unit (t:ℝ):‖M.gateAt P s u z t‖≤1:=by
  by_cases h:t∈Ioc s u
  · rw [gateAt,indicator_of_mem h];exact M.flightSample_unit ..
  simp [gateAt,h]
theorem scaledAt_bound (hp:M.inside P) (hs:0≤s) (hu:u≤M.T) (x:Visit):
    ‖M.scaledAt P s u z x‖≤1 ∧
    ‖M.scaledAt P s u z x‖^2≤exp (-(M.aperture P x.1*‖M.momentum z.1‖)):=by
  by_cases h:x.1∈Ioc s u
  · have l:=M.shade_le P hp (show x.1∈Icc 0 M.T from ⟨hs.trans h.1.le,h.2.trans hu⟩)
    have r:=mul_le_mul_of_nonneg_right l (norm_nonneg (M.momentum z.1))
    have k:=mul_nonneg (M.shade_pos P).le (norm_nonneg (M.momentum z.1))
    rw [scaledAt,gateAt,indicator_of_mem h,norm_mul,M.flightSample_norm,Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _),←exp_add,exp_le_one_iff,←exp_nat_mul,exp_le_exp]
    push_cast;constructor <;> linarith
  simp [scaledAt,gateAt,h,exp_nonneg]

end Model

end UV.OpticalMoment
