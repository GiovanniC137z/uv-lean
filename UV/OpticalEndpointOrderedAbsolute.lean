import UV.OpticalEndpointOrderedSign
import UV.OpticalEndpointOrderedTrace

/-! Absolute integration of zero-charge cycles in the joint duration and charged momentum variables. Taking the norm before the mode sum is exact because each word length has one sign. -/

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


open SlabOrder
def wordSign (n:ℕ) := ∏ i:Idx n,M.orientationSign (decide (i.val%2=0))
theorem wordSign_unit (n:ℕ) : ‖M.wordSign n‖=1 := by simp [wordSign,norm_prod,M.orientationSign_unit]
variable (p:M.Path)
theorem timeSign (n:ℕ) (k:Site) (v:Idx n→ℝ) :
    M.timedWord p k n v=M.wordSign n*(‖M.timedWord p k n v‖:ℂ) := by
  rw [timedWord,wordSign,norm_prod,Complex.ofReal_prod,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _=>M.band_sign ..

def timeMass (n:ℕ) (k:Site) := ∫ v,‖M.timedWord p k n v‖ ∂M.durations n
theorem time_mass_nn (n:ℕ) (k:Site) : 0≤M.timeMass p n k:=integral_nonneg fun _=>norm_nonneg _
theorem time_signed (n:ℕ) (k:Site) :
    (∫ v,M.timedWord p k n v ∂M.durations n)=M.wordSign n*(M.timeMass p n k:ℂ) := by
  rw [timeMass,←integral_complex_ofReal,←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (M.timeSign p n k))

theorem time_mass_sum (hp:M.inside p) (n:ℕ) :
    HasSum (M.timeMass p n) ‖M.orderedCycle p noField 0 n‖ := by
  have h:=M.time_trace p hp n
  simp_rw [M.time_signed] at h
  have a:Summable (M.timeMass p n):=by
    simpa only [norm_mul,M.wordSign_unit,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (M.time_mass_nn ..)] using h.summable.norm
  have v:=h.tsum_eq
  rw [tsum_mul_left,←Complex.ofReal_tsum] at v
  rw [←v,norm_mul,M.wordSign_unit,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg (M.time_mass_nn p n))]
  exact a.hasSum

def modesLog := -(∑' n:ℕ,(∑' k,∫ v,M.timedWord p k n v ∂M.durations n)/((n:ℂ)+1))
theorem modes_partition (hp:M.inside p) :
    Complex.exp (M.modesLog p)=(M.background p:ℂ) := by
  simp only [background,realPartition,if_pos hp,←(M.ordered_positive p noField 0).1,
    modesLog,orderedLog,(M.time_trace p hp _).tsum_eq]

theorem joint_log_cost (small:2*|M.g|<M.m) :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→
      Summable (fun n=>∑' k,M.timeMass p n k) ∧
      (∑' n,∑' k,M.timeMass p n k)≤C*M.B p := by
  obtain ⟨c,a,b⟩:=M.ordered_abs
  have z:=M.contraction_nn
  have l:=M.contraction_lt small
  have u:=summable_geometric_of_lt_one (sq_nonneg M.contraction)
    (by rw [sq];exact mul_lt_one_of_nonneg_of_lt_one_left z l l.le)
  refine ⟨c*(∑' n:ℕ,(M.contraction^2)^n),mul_nonneg a (tsum_nonneg fun _=>by positivity),
    fun p hp=>?_⟩
  simp_rw [(M.time_mass_sum p hp _).tsum_eq]
  have d:=u.mul_left (c*M.B p)
  have h (n:ℕ):‖M.orderedCycle p noField 0 n‖≤c*M.B p*(M.contraction^2)^n:=
    (norm_integral_le_integral_norm _).trans (b p hp noField 0 n)
  have i:=d.of_nonneg_of_le (fun _=>norm_nonneg _) h
  refine ⟨i,(i.tsum_le_tsum h d).trans_eq ?_⟩
  rw [tsum_mul_left]
  ring

end Model

end UV.OpticalMoment
