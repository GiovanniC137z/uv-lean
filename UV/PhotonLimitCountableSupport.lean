import UV.PhotonLimitTestState

/-! Every measurable complex-valued function of an arbitrary real coordinate family is determined by countably many coordinates. The sigma algebra here is exactly the cylinder sigma algebra. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Cylinder
open TopologicalSpace
variable {I:Type}


def supported (I:Type):MeasurableSpace (I→ℝ) where
  MeasurableSet' s:=∃ t:Set I,t.Countable ∧
    ∀ x y:I→ℝ,(∀ i∈t,x i=y i)→(x∈s↔y∈s)
  measurableSet_empty:=⟨∅,countable_empty,fun _ _ _=>by simp⟩
  measurableSet_compl:=by
    rintro s ⟨t,b,e⟩
    exact ⟨t,b,fun x y h=>not_congr (e x y h)⟩
  measurableSet_iUnion:=by
    intro s h
    choose t b e using h
    refine ⟨⋃ n,t n,countable_iUnion b,fun x y l=>?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n=>e n x y fun i p=>l i (mem_iUnion.mpr ⟨n,p⟩)

theorem all_supported:(inferInstance:MeasurableSpace (I→ℝ))≤supported I:=by
  apply iSup_le
  intro i
  rintro _ ⟨s,_,rfl⟩
  refine ⟨{i},countable_singleton _,fun x y e=>?_⟩
  change x i∈s↔y i∈s
  rw [e i (mem_singleton i)]

theorem small {g:(I→ℝ)→ℂ} (m:Measurable g):
    ∃ t:Set I,t.Countable ∧ ∀ x y:I→ℝ,(∀ i∈t,x i=y i)→g x=g y:=by
  have b:=isBasis_countableBasis ℂ
  haveI:Countable ↥(countableBasis ℂ):=(countable_countableBasis ℂ).to_subtype
  have h (v:countableBasis ℂ):∃ t:Set I,t.Countable ∧
      ∀ x y:I→ℝ,(∀ i∈t,x i=y i)→(g x∈v.val↔g y∈v.val):=
    all_supported _ (m (b.isOpen v.property).measurableSet)
  choose t p e using h
  refine ⟨⋃ v,t v,countable_iUnion p,fun x y a=>?_⟩
  by_contra c
  obtain ⟨u,i,j,k⟩:=b.exists_subset_of_mem_open
    (show g x∈({g y}:Set ℂ)ᶜ from c) isClosed_singleton.isOpen_compl
  have w:g y∈u:=(e ⟨u,i⟩ x y fun l o=>a _ (mem_iUnion.mpr ⟨_,o⟩)).mp j
  exact k w rfl

theorem factor {g:(I→ℝ)→ℂ} (m:Measurable g):
    ∃ t:Set I,t.Countable ∧ ∃ v:(↥t→ℝ)→ℂ, Measurable v ∧
      ∀ x,g x=v (fun i=>x i.val):=by
  classical
  obtain ⟨t,a,b⟩:=small m
  let u (y:t→ℝ) (i:I):=if p:i∈t then y ⟨i,p⟩ else 0
  refine ⟨t,a,g ∘ u,m.comp ?_,fun x=>b _ _ (fun i h=>?_)⟩
  · apply measurable_pi_lambda
    intro i
    by_cases h:i∈t
    · simp only [u,dif_pos h]
      exact measurable_pi_apply _
    simp only [u,dif_neg h]
    exact measurable_const
  simp only [u,dif_pos h]

end Cylinder
end UV.PhotonLimit
