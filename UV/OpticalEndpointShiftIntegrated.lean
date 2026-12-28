import UV.OpticalEndpointShiftRooted
import UV.OpticalEndpointShiftDominated

/-! Integrate the rooted word over its time and then its coupling. The geometric length bound supplies a single summable majorant for both operations. -/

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

theorem loop_jet_m (v:Continuous V) (i j:Bool) (n:ℕ) :
    Measurable (fun t=>M.jet V j t n i t) := by
  have c:Measurable (fun u:ℝ × (Fin n→ℝ)=>M.rawString V j u.1 n u.2 i u.1) :=
    M.string_m (w:=fun _=>V) (v.measurable.comp measurable_snd)
      measurable_fst i j measurable_snd measurable_fst
  exact (c.stronglyMeasurable.integral_prod_right' (ν:=M.visitTimes n)).measurable

theorem rooted_m (v:Continuous V) (n:ℕ) : Measurable (M.rooted V n) :=
  ((v.measurable.mul (M.loop_jet_m v _ _ _)).add
    ((continuous_star.measurable.comp v.measurable).mul (M.loop_jet_m v _ _ _))).neg
def cyclicMajor (n:ℕ) := 2*|M.g| * (M.durationMass (n+1)).toReal
def cyclicValue (V:ℝ→ℂ) (n:ℕ) := ∫ t,M.rooted V n t ∂M.slab

theorem cycle_power {r:ℝ} (hr:r∈Icc (0:ℝ) 1) (n:ℕ) (z:ℂ) :
    ‖(r:ℂ)^n*z‖≤‖z‖ := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2)

theorem rooted_bound (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (n:ℕ) (t:ℝ) :
    ‖M.rooted V n t‖≤M.cyclicMajor n := by
  rw [rooted,norm_neg]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_conj,cyclicMajor,two_mul,add_mul]
  exact add_le_add (mul_le_mul (b _) (M.jet_bound v b ..) (norm_nonneg _) (abs_nonneg _))
    (mul_le_mul (b _) (M.jet_bound v b ..) (norm_nonneg _) (abs_nonneg _))

theorem major_summable (small:2*|M.g|<M.m) : Summable M.cyclicMajor :=
  ((summable_nat_add_iff 1).mpr
    (ENNReal.summable_toReal (M.times_summable small).ne)).mul_left _

theorem integrated_roots (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m)
    (r:ℝ) (hr:r∈Icc (0:ℝ) 1) :
    HasSum (fun n=>(r:ℂ)^(n+1)*M.cyclicValue V n) (slopeRate M.m M.T V r) := by
  have h:=integrated_series M.ht
    (f:=fun n t=>(r:ℂ)^(n+1)*M.rooted V n t) (fun n=>(M.rooted_m v n).const_mul _)
    (M.major_summable small)
    (fun n t _=>(cycle_power hr _ _).trans (M.rooted_bound v b n t))
    (fun _ ht=>M.root_series v b small hr ht)
  simpa only [integral_const_mul,cyclicValue,slopeRate,slab] using h

end Model

end UV.OpticalMoment
