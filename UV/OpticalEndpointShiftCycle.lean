import UV.OpticalEndpointShiftAssembly
import UV.OpticalEndpointHopExpanded

/-! One unmarked fermion cycle. Cut the first hop and keep its neighbour at time t. The rest of the return is a full variable-length directed string. -/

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


open Hopping
abbrev Cycle := Bool × ℝ × Site × Tape

def cycles : Measure Cycle := (Measure.count (α:=Bool)).prod
  (M.slab.prod (Measure.count.prod M.strings))

def vHop (p:M.Path) (k:Site) := M.field p (fun _=>1) k

theorem vHop_m {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {k:Ω→Site}
    (hp:Measurable p) (hk:Measurable k) :
    Measurable (Function.uncurry (fun z=>M.vHop (p z) (k z))) :=
  M.field_m (φ:=fun _ _=>1) hp hk measurable_const

theorem vHop_price (hb:M.E.b=0) (p:M.Path) (k:Site) (t:ℝ) :
    ‖M.vHop p k t‖≤|M.g| := M.scalar_price hb p _ (fun _=>norm_one) _

theorem vHop_sum :
    ∃ C:ℝ,0≤C ∧ ∀ p:M.Path,M.inside p→∀ t∈Icc (0:ℝ) M.T,
      (∫⁻ k,‖M.vHop p k t‖ₑ ∂Measure.count)≤ENNReal.ofReal (C*M.demand p t) := by
  obtain ⟨C,h,b⟩:=M.trace_price
  obtain ⟨L,l,u⟩:=M.symbol_bound
  refine ⟨L*C,mul_nonneg l h,?_⟩
  intro p hp t ht
  obtain ⟨s,c⟩:=b _ (M.inside_point hp ht) M.bias
  have a:=s.mul_left L
  rw [lintegral_count]
  simp only [←ofReal_norm_eq_enorm,vHop,field,M.drive_norm _ _ (φ:=fun _=>1) (fun _=>norm_one)]
  refine (ENNReal.tsum_le_tsum fun k=>ENNReal.ofReal_le_ofReal
    (u _ (p.property _ ht) (M.charged k))).trans ?_
  unfold charged
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>mul_nonneg l (M.envelope_nn _ _)) a,
    tsum_mul_left,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left c l)

def cycleOut (p:M.Path) (q:Cycle) (y:ℝ) :=
  flipEntry q.1 (M.vHop p q.2.2.1 y)*M.bareSlot (!q.1) y q.2.1
def cycleBack (p:M.Path) (q:Cycle) (z:ℝ) :=
  flipEntry (!q.1) (M.vHop p q.2.2.1 q.2.1)*
    M.paidHops (M.vHop p q.2.2.1) q.1 q.1 q.2.1 z q.2.2.2

theorem cycleOut_le (hb:M.E.b=0) (p:M.Path) (q:Cycle) (y:ℝ) :
    ‖M.cycleOut p q y‖≤|M.g| := by
  rw [cycleOut,norm_mul,flip_price]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((M.bareSlot_le ..).trans
    (M.bareDecay_range ..).2)).trans (M.vHop_price hb ..)

theorem cycleBack_le (hb:M.E.b=0) (p:M.Path) (q:Cycle) (z:ℝ) :
    ‖M.cycleBack p q z‖≤‖M.vHop p q.2.2.1 q.2.1‖ := by
  rw [cycleBack,norm_mul,flip_price]
  exact mul_le_of_le_one_right (norm_nonneg _) (M.paid_unit (M.vHop_price hb p _) ..)

def cycleRoot (q:Cycle) : ℂ := -1/((q.2.2.2.1:ℂ)+2)
theorem cycleRoot_small (q:Cycle) : ‖cycleRoot q‖≤1 := by
  rw [cycleRoot,norm_div,norm_neg,norm_one,show (q.2.2.2.1:ℂ)+2=((q.2.2.2.1:ℝ)+2:ℝ) by push_cast;rfl,
    Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) q.2.2.2.1]) (by positivity)

end Model

end UV.OpticalMoment
