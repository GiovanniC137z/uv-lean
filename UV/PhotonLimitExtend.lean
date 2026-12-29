import UV.PhotonLimitEncode
import UV.PhotonLimitTube
import Mathlib.Topology.TietzeExtension

/-! On each compact dual bound, a bounded weakly continuous real test is the restriction of a continuous character-space function with the same uniform bound. -/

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


open BoundedContinuousFunction
open scoped BoundedContinuousFunction
abbrev Observation (F:Type) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]:=WeakDual ℝ F→ᵇℝ

theorem Gauge.extension (p:Gauge F) (M:ℝ) (g:Observation F):
    ∃ a:C(Space F,ℝ),(∀ y,|a y|≤‖g‖) ∧
      ∀ x:WeakDual ℝ F,(∀ f,|x f|≤M*p.w f)→a (encode x)=g x:=by
  let j:=encode ∘ p.includeWeak M
  have i:Function.Injective j:=by
    intro x y e
    have h:=encode_inj e
    exact Subtype.ext (congrArg (fun z:WeakDual ℝ F=>(⇑z:F→ℝ)) h)
  have c:Continuous j:=encode_ct.comp (p.include_ct M)
  let g':C(p.block M,ℝ):=⟨fun x=>g (p.includeWeak M x),g.continuous.comp (p.include_ct M)⟩
  have h (z:p.block M):g' z∈Icc (-‖g‖) ‖g‖:=
    abs_le.mp (by rw [←Real.norm_eq_abs];exact g.norm_coe_le_norm _)
  obtain ⟨a,b,t⟩:=g'.exists_extension_forall_mem_of_isClosedEmbedding h
    (nonempty_Icc.mpr (neg_le_self (norm_nonneg _))) (c.isClosedEmbedding i)
  refine ⟨a,fun y=>abs_le.mpr (b y),?_⟩
  intro x d
  obtain ⟨y,rfl⟩:=p.member M x d
  exact congrFun t y

end Testing
end UV.PhotonLimit
