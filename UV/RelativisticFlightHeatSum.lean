import UV.RelativisticFlightHeatVertex

/-! Uniform translated spatial counting estimates. Squaring the differentiated heat hop pays the full exponent (3+2b)α/2 in the radial occupation. -/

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
open UV.FixedShell
variable {d:ℕ}

def anchorConstant:=M.trace_price.choose
theorem anchorConstant_nn:0≤M.anchorConstant:=M.trace_price.choose_spec.1
theorem squared_envelope :
    ∃ C:ℝ,0≤C ∧ ∀ r∈Ioc (0:ℝ) 1,∀ y:S,
      Summable (fun k=>M.envelope r (M.momentum k+y)^2) ∧
      (∑' k,M.envelope r (M.momentum k+y)^2)≤C*M.E.rate r:=by
  obtain ⟨C,h,b⟩:=ordered_torus_gaussian_shift M.spacings M.hk
  refine ⟨C,h,?_⟩
  intro r hr y
  have u:=M.pulse_pos hr.1
  obtain ⟨s,p⟩:=b (M.pulse r^2) (sq_pos_of_pos u)
    (pow_le_one₀ u.le (M.comparison hr).2.2) y
  rw [sqrt_sq u.le] at p
  have e (x:S):M.envelope r x^2=M.loss r^2*exp (-(M.κ*M.pulse r^2)*‖x‖^2):=by
    rw [envelope,heat,mul_pow,←exp_nat_mul];congr 2;push_cast;ring
  simp_rw [e]
  refine ⟨s.mul_left _,?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left p (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h
  rw [loss,←pow_mul,←pow_add]
  apply M.price_power hr
  unfold Exponents.detPower
  push_cast;exact le_of_eq (by ring)

def squareConstant:=M.squared_envelope.choose
theorem squareConstant_nn:0≤M.squareConstant:=M.squared_envelope.choose_spec.1

theorem anchor_sum {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) (y:S):
    (∫⁻ k,ENNReal.ofReal (M.envelope r (M.momentum k+y)) ∂Measure.count)≤
      ENNReal.ofReal (M.anchorConstant*M.E.rate r):=by
  obtain ⟨a,b⟩:=M.trace_price.choose_spec.2 r hr y
  rw [lintegral_count,←ENNReal.ofReal_tsum_of_nonneg (fun _=>M.envelope_nn ..) a]
  exact ENNReal.ofReal_le_ofReal b

theorem square_sum {r:ℝ} (hr:r∈Ioc (0:ℝ) 1) (y:S):
    (∫⁻ k,ENNReal.ofReal (M.envelope r (M.momentum k+y)^2) ∂Measure.count)≤
      ENNReal.ofReal (M.squareConstant*M.E.rate r):=by
  obtain ⟨a,b⟩:=M.squared_envelope.choose_spec.2 r hr y
  rw [lintegral_count,←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) a]
  exact ENNReal.ofReal_le_ofReal b

end Model

end UV.OpticalMoment
