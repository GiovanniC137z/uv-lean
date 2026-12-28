import UV.OpticalEndpointSymbol
import UV.OpticalEndpointReal

/-! Polynomial propagation and a single path integral controlling every finite spatial cutoff of the normalized matter determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
variable (M : Model)

def field (p : M.Path) (φ : ℝ→ℂ) (k : Site) := M.drive p (M.momentum k) φ
def G (p : M.Path) (φ : ℝ→ℂ) (k : Site) := Flow.green M.m M.T (M.field p φ k)
def factor (p : M.Path) (φ : ℝ→ℂ) (k : Site) := Flow.diagonal M.m (M.field p φ k) M.T

theorem dressed_bound :
    ∃ C : ℝ,0<C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      ∀ k : Site,∀ i j : Bool,∀ t∈Icc (0:ℝ) M.T,∀ s∈Icc (0:ℝ) M.T,
        ‖M.G p φ k i j t s‖≤C*M.size p := by
  obtain ⟨C,hC,q⟩:=M.accumulated
  have m:=M.hm
  refine ⟨1+C/(4*M.m),by positivity,?_⟩
  intro p hp φ u v k i j t ht s hs
  refine (Flow.point_bound m (M.drive_c p (M.momentum k) u) hs ht i j).trans ?_
  unfold Flow.expense size
  have a:=div_le_div_of_nonneg_right (q p hp (M.momentum k) φ u v) (by positivity : 0≤4*M.m)
  rw [mul_div_right_comm] at a
  nlinarith only [a,M.B_nonneg p,show 0≤C/(4*M.m) by positivity]

theorem finite_cost :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      ∀ s : Finset Site,(∑ k ∈ s, Flow.area (M.field p φ k) M.T) ≤ C*M.B p := by
  obtain ⟨L,hL,b⟩:=M.symbol_bound
  obtain ⟨C,hC,q⟩:=M.trace_price
  refine ⟨L*C,mul_nonneg hL hC,?_⟩
  intro p hp φ u v s
  have h (k : Site) (_ : k∈s) : IntervalIntegrable (fun t=>‖M.field p φ k t‖) volume 0 M.T :=
    (M.drive_c p (M.momentum k) u).norm.intervalIntegrable _ _
  unfold Flow.area B occupy neutralRadialOccupation
  rw [←intervalIntegral.integral_finset_sum h,←intervalIntegral.integral_const_mul]
  have i : IntervalIntegrable (fun t=>∑ k∈s,‖M.field p φ k t‖) volume 0 M.T := by
    have eq : (fun t=>∑ k∈s,‖M.field p φ k t‖) = ∑ k∈s,fun t=>‖M.field p φ k t‖ :=
      funext fun t=>by rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum s h
  apply intervalIntegral.integral_mono_on M.ht.le i
    (((sampled_cont M.E.cost p).intervalIntegrable_of_Icc M.ht.le).const_mul _)
  intro t ht
  have r:=M.inside_point hp ht
  obtain ⟨a,g⟩:=q _ r 0
  simp only [add_zero] at a g
  simp only [field,M.drive_norm p _ v]
  refine (Finset.sum_le_sum (fun k _=>b _ r.1 (M.momentum k))).trans ?_
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((a.sum_le_tsum s (fun _ _=>M.envelope_nn _ _)).trans g) hL

theorem single_cost (p : M.Path) {φ : ℝ→ℂ} (u : Continuous φ) (k : Site) :
    1≤‖M.factor p φ k‖ ∧ log ‖M.factor p φ k‖ ≤ Flow.area (M.field p φ k) M.T := by
  obtain ⟨l,h⟩:=Flow.vacuum_band M.hm (M.drive_c p (M.momentum k) u) M.ht.le
  exact ⟨l,(log_le_iff_le_exp (zero_lt_one.trans_le l)).mpr h⟩

end Model

end UV.OpticalMoment
