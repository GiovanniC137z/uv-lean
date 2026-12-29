import UV.OpticalEndpointLightExtension

/-! A complete orthonormal resolution by shifted form eigenvectors. The Hilbert basis is constructed from compactness, including in infinite dimension. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution
open UV.WilsonForm UV.WilsonForm.Lowest ContinuousLinearMap
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable (J:V→L[ℂ] Z)

def Good (A S:Set Z):Prop:=S⊆A ∧ Orthonormal ℂ ((↑):S→Z)
theorem maximal (A:Set Z):∃ S,Good A S ∧ ∀ U,Good A U→S⊆U→U=S:=by
  have t:=zorn_subset_nonempty {b|Good A b} ?_ ∅ (show Good A ∅ from
    ⟨empty_subset _,orthonormal_empty ℂ Z⟩)
  · obtain ⟨S,_,s⟩:=t
    exact ⟨S,s.1,fun U h e=>s.eq_of_ge h e⟩
  intro c hc cc _
  refine ⟨⋃₀ c,⟨sUnion_subset fun u p=>(hc p).1,orthonormal_sUnion_of_directed
    cc.directedOn fun u hu=>(hc hu).2⟩,fun _=>Set.subset_sUnion_of_mem⟩

theorem augment {A S:Set Z} (g:Good A S) (z:Z) (a:z∈A) (n:‖z‖=1) (h:∀ x∈S,⟪x,z⟫=0):
    Good A (insert z S):=by
  refine ⟨insert_subset a g.1,?_,?_⟩
  · rintro ⟨v,hv⟩
    rcases eq_or_mem_of_mem_insert hv with rfl|q
    · exact n
    exact g.2.1 ⟨v,q⟩
  rintro ⟨v,hv⟩ ⟨w,hw⟩ d
  have y:v≠w:=fun e=>d (Subtype.ext e)
  change ⟪v,w⟫=0
  rcases eq_or_mem_of_mem_insert hv with rfl|q
  · exact inner_eq_zero_symm.mpr (h _ ((eq_or_mem_of_mem_insert hw).resolve_left y.symm))
  rcases eq_or_mem_of_mem_insert hw with rfl|p
  · exact h _ q
  exact g.2.2 (show (⟨v,q⟩:S)≠⟨w,p⟩ from fun e=>y (congrArg Subtype.val e))

variable [CompleteSpace V] [CompleteSpace Z]
structure Frame where
  I:Type
  b:HilbertBasis I ℂ Z
  w:I→V
  E:I→ℝ
  value:∀ i,J (w i)=b i
  level:∀ i,Level J (E i) (w i)
  pos:∀ i,1≤E i

theorem decompose (h:Compact J) (d:DenseRange J):Nonempty (Frame J):=by
  obtain ⟨S,g,e⟩:=maximal {z|admitted J z}
  have q:(Submodule.span ℂ S)ᗮ=⊥:=by
    rw [eq_bot_iff]
    intro x hx
    change x=0
    by_contra n
    obtain ⟨v,p,t,u⟩:=reduce J S g.1 h d n (fun z a=>
      (Submodule.mem_orthogonal _ x).mp hx _ (Submodule.subset_span a))
    have k:v∈S:=e _ (augment g v p t u) (S.subset_insert v) ▸ mem_insert v S
    exact zero_ne_one ((norm_eq_zero.mpr (inner_self_eq_zero.mp (u v k))).symm.trans t)
  have f:(Submodule.span ℂ (range ((↑):S→Z)))ᗮ=⊥:=by simpa using q
  let B:=HilbertBasis.mkOfOrthogonalEqBot g.2 f
  have r:⇑B=((↑):S→Z):=HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  choose y a t using fun i:S=>g.1 i.property
  choose E o m using t
  exact ⟨⟨S,B,y,E,fun i=>by rw [r];exact a i,m,o⟩⟩

end Resolution

end UV.RadialLight
