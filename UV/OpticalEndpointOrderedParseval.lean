import UV.OpticalEndpointOrderedGauss

/-! Parseval for the whole moving charge configuration. The time-domain square contains all overlaps, including coincident and oppositely oriented segments. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


variable {ι:Type} (s:Finset ι) (p:M.Path) (k:Site) (a:ι→Address) (n:ι→LiftIndex) (c:ι→ℝ)
def chargeHistory (t:ℝ) := ∑ i∈s,(c i:ℂ)*M.chargeSlice p k (a i) t
def chargeMode (ν:ℝ) := ∑ i∈s,(c i:ℂ)*M.sourceWave p (a i) (n i) (k,ν) none

theorem charge_mode (ν:ℝ) :
    intervalAmplitude 0 M.T (M.chargeHistory s p k a c) ν=M.chargeMode s p k a n c ν := by
  have i (j:ι) :
      Integrable (fun t=>(c j:ℂ)*(M.chargeSlice p k (a j) t*UV.openingFourierWave ν t)) M.slab := by
    refine Integrable.const_mul (Integrable.of_bound
      ((M.chargeSlice_m p k (a j)).mul (UV.opening_fourier_wave_continuous ν).measurable).aestronglyMeasurable
      ‖M.electricFactor k (a j)‖ (ae_of_all _ fun t=>?_)) _
    rw [norm_mul,UV.opening_fourier_wave_norm, mul_one]
    exact M.chargeSlice_le ..
  rw [intervalAmplitude,intervalIntegral.integral_of_le M.ht.le,chargeMode]
  simp only [chargeHistory,Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun j _=>i j)]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [integral_const_mul,←intervalIntegral.integral_of_le M.ht.le,←M.temporal_fourier p k _ (n j)]
  rfl

theorem configuration_parseval :
    Integrable (fun ν=>‖M.chargeMode s p k a n c ν‖^2) ∧
    (∫ ν,‖M.chargeMode s p k a n c ν‖^2)=
      2*π*(∫ t,‖M.chargeHistory s p k a c t‖^2 ∂M.slab) := by
  have m:Measurable (M.chargeHistory s p k a c):=Finset.measurable_sum s
    (fun j _=>(M.chargeSlice_m p k (a j)).const_mul _)
  have b (t:ℝ) : ‖M.chargeHistory s p k a c t‖≤∑ j∈s,‖(c j:ℂ)‖*‖M.electricFactor k (a j)‖ := by
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _=>?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (M.chargeSlice_le ..) (norm_nonneg _)
  simp_rw [←M.charge_mode]
  exact interval_parseval M.ht _ m _ b

end Model

end UV.OpticalMoment
