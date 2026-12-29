import UV.RelativisticFlightSeaMatrix

/-! Real squared bounds for every finite set of sites imply the full counting integral. Two such families may be paired at the same trace momentum by Cauchy–Schwarz. -/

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
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}

def summed (f:Site→ℝ≥0∞) (C:ℝ≥0∞):=(∑' k,f k^2)≤C^2
variable {f g:Site→ℝ≥0∞} {C E:ℝ≥0∞}

theorem summed.point (a:summed f C) (k:Site):f k≤C:=
  (ENNReal.pow_le_pow_left_iff (by decide:2≠0)).mp
    (le_trans (ENNReal.le_tsum k) (show (∑' y,f y^2)≤C^2 from a))
theorem summed.times (a:summed f C) (e:ℝ≥0∞):summed (fun k=>e*f k) (e*C):=by
  simp only [summed,mul_pow,ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl a
theorem summed.pair (a:summed f C) (b:summed g E):
    (∫⁻ k,f k*g k ∂Measure.count)≤C*E:=by
  apply two_squares (measurable_of_countable _) (measurable_of_countable _)
  · rw [lintegral_count];exact a
  · rw [lintegral_count];exact b

theorem summed.finite {u:Site→ℝ} {c:ℝ} (h:∀ k,0≤u k)
    (b:∀ s:Finset Site,∑ k∈s,u k≤c^2):
    summed (fun k=>ENNReal.ofReal (√(u k))) (ENNReal.ofReal |c|):=by
  have e:Summable u:=summable_of_sum_le h b
  simp only [summed,←ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt (h _),
    ←ENNReal.ofReal_pow (abs_nonneg _),sq_abs,←ENNReal.ofReal_tsum_of_nonneg h e]
  exact ENNReal.ofReal_le_ofReal (le_of_tendsto' e.hasSum b)

theorem summed.real {u:Site→ℝ} {c:ℝ} (a:0≤c) (h:∀ k,0≤u k)
    (b:∀ s:Finset Site,∑ k∈s,u k^2≤c^2):summed (fun k=>ENNReal.ofReal (u k)) (ENNReal.ofReal c):=by
  have e:=summed.finite (u:=fun k=>u k^2) (fun _=>sq_nonneg _) b
  simpa only [sqrt_sq (h _),abs_of_nonneg a] using e

end Model

end UV.OpticalMoment
