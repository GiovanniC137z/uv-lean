import UV.PhotonLimitLaw
import Mathlib.Topology.Algebra.Module.WeakDual

/-! Weak compactness for sets of linear functionals controlled by one continuous seminorm. Only continuity at the origin and the zero value of the controlling function are needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Testing
variable {F:Type} [AddCommGroup F]
variable [Module ℝ F] [TopologicalSpace F]
variable [IsTopologicalAddGroup F]


structure Gauge (F:Type) [TopologicalSpace F] [Zero F] where
  w:F→ℝ
  nn:∀ x,0≤w x
  zero:w 0=0
  ct:ContinuousAt w 0

namespace Gauge
variable (p:Gauge F) (M:ℝ)
def block:Set (F→ℝ):={x| (∀ f,|x f|≤M*p.w f) ∧ (∀ f g,x (f+g)=x f+x g) ∧
    ∀ (r:ℝ) f,x (r • f)=r*x f}

omit [IsTopologicalAddGroup F] in
theorem closed:IsClosed (p.block M):=by
  simp only [block,setOf_and,setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun f=>isClosed_le (continuous_apply f).abs continuous_const)
    (IsClosed.inter (isClosed_iInter fun f=>isClosed_iInter fun g=>?_)
      (isClosed_iInter fun r=>isClosed_iInter fun f=>?_))
  · exact isClosed_eq (continuous_apply _) ((continuous_apply f).add (continuous_apply g))
  exact isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply f))

instance compact:CompactSpace ↥(p.block M):=by
  apply isCompact_iff_compactSpace.mp
  have h:IsCompact {x:F→ℝ|∀ f,x f∈Icc (-(M*p.w f)) (M*p.w f)}:=
    isCompact_pi_infinite fun _=>isCompact_Icc
  exact h.of_isClosed_subset (p.closed M) fun _ a f=>abs_le.mp (a.1 f)

def linear (x:p.block M):F→ₗ[ℝ] ℝ where
  toFun:=x.val
  map_add':=x.property.2.1
  map_smul':=x.property.2.2
theorem cont (x:p.block M):Continuous (p.linear M x):=by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero,map_zero]
  have h:=(p.ct.tendsto.const_mul M)
  rw [p.zero,mul_zero] at h
  refine squeeze_zero (fun _=>dist_nonneg) (fun f=>?_) h
  rw [dist_zero_right,Real.norm_eq_abs]
  exact x.property.1 f

def includeWeak (x:p.block M):WeakDual ℝ F:=
  (⟨p.linear M x,p.cont M x⟩:F→L[ℝ] ℝ)
theorem include_ct:Continuous (p.includeWeak M):=
  WeakDual.continuous_of_continuous_eval fun f=>(continuous_apply f).comp continuous_subtype_val

theorem member (x:WeakDual ℝ F) (h:∀ f,|x f|≤M*p.w f):∃ y:p.block M,p.includeWeak M y=x:=
  ⟨⟨x,h,map_add x,fun r f=>map_smul x r f⟩,rfl⟩
end Gauge

end Testing
end UV.PhotonLimit
