import UV.OpticalEndpointShiftIntegrated

/-! The integral over the coupling supplies one inverse cycle length. This establishes the relative determinant expansion for every continuous scalar phase of the small hop. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Flow
variable {V:ℝ→ℂ}

def cycleLog (V:ℝ→ℂ) := ∫ r in (0:ℝ)..1,slopeRate M.m M.T V r

theorem cycle_avg (z:ℂ) (n:ℕ) :
    (∫ r in Ioc (0:ℝ) 1,(r:ℂ)^(n+1)*z) = z/((n:ℂ)+2) := by
  rw [integral_mul_const]
  simp_rw [←Complex.ofReal_pow]
  rw [integral_complex_ofReal,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp only [one_pow,zero_pow (show n+1+1≠0 by omega),sub_zero]
  push_cast
  ring

theorem cycle_expansion (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m) :
    HasSum (fun n=>M.cyclicValue V n/((n:ℂ)+2)) (M.cycleLog V) := by
  have u:Summable (fun n=>‖M.cyclicValue V n‖):=by
    simpa using (M.integrated_roots v b small 1 (right_mem_Icc.mpr zero_le_one)).summable.norm
  have h:=integrated_series zero_lt_one
    (f:=fun n (r:ℝ)=>(r:ℂ)^(n+1)*M.cyclicValue V n) (fun _=>by fun_prop) u
    (fun _ _ hr=>cycle_power hr _ _) (M.integrated_roots v b small)
  simpa only [cycle_avg,cycleLog] using h

theorem cycle_exp (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m) :
    Flow.diagonal M.m V M.T=Complex.exp (∑' n,M.cyclicValue V n/((n:ℂ)+2)) := by
  rw [(M.cycle_expansion v b small).tsum_eq,cycleLog]
  exact exact_exponential M.hm M.ht v

end Model

end UV.OpticalMoment
