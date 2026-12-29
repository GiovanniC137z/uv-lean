import UV.RelativisticFlightTowerProfile

/-! Exact time primitive on the real slab. It gives the required inverse decay in the temporal Fourier variable, even when the interval degenerates. -/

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
open AllStrength SlabKernel
namespace Tower
namespace Visits
variable {n:ℕ}

open UV

theorem diff (ν t:ℝ):HasDerivAt (openingFourierWave ν)
    (openingFourierWave ν t*((ν:ℂ)*Complex.I)) t:=by
  simpa [openingFourierWave] using
    ((((hasDerivAt_id' t).ofReal_comp.const_mul (ν:ℂ)).mul_const Complex.I).cexp)

theorem boundary (ν a b:ℝ):
    (∫ t in a..b,openingFourierWave ν t)*((ν:ℂ)*Complex.I)=
    openingFourierWave ν b-openingFourierWave ν a:=by
  rw [←intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>diff ν x) ?_
  exact ((opening_fourier_wave_continuous ν).mul continuous_const).intervalIntegrable ..

theorem span (ν:ℝ) {a b T:ℝ} (h:0<T) (p:0≤a) (q:b≤T):
    ‖∫ t in Ioc a b,openingFourierWave ν t‖≤(T+2)/(1+|ν|):=by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total b a with z|z
  · rw [Ioc_eq_empty_of_le z,setIntegral_empty,norm_zero,zero_mul];positivity
  rw [←intervalIntegral.integral_of_le z,mul_add,mul_one]
  apply add_le_add
  · apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun x _=>(opening_fourier_wave_norm ν x).le)).trans
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr z)]
    exact (sub_le_self _ p).trans q
  rw [←Real.norm_eq_abs,←Complex.norm_real,←mul_one ‖(ν:ℂ)‖,←Complex.norm_I,←norm_mul,
    ←norm_mul,boundary]
  exact (norm_sub_le ..).trans (by simp [opening_fourier_wave_norm]; norm_num)

end Visits
end Tower
end Model
end UV.OpticalMoment
