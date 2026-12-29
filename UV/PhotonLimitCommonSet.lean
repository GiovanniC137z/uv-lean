import UV.PhotonLimitRealize

/-! Lift identities from individual tests to simultaneous assertions on one event of probability one. No separability assumption on the space of all random variables is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


theorem sequence_in_range {Y A:Type} [TopologicalSpace Y] [SecondCountableTopology Y] [Nonempty A]
    (S:A→Y):∃ q:ℕ→A,∀ a:A,∃ n:ℕ→ℕ,Tendsto (fun i=>S (q (n i))) atTop (𝓝 (S a)):=by
  haveI :Nonempty (Set.range S):=⟨⟨S (Classical.arbitrary A),Set.mem_range_self _⟩⟩
  obtain ⟨u,d⟩:=TopologicalSpace.exists_dense_seq (Set.range S)
  choose q h using fun i=>(u i).property
  refine ⟨q,fun a=>?_⟩
  let v:Set.range S:=⟨S a,Set.mem_range_self _⟩
  obtain ⟨f,b,e⟩:=mem_closure_iff_seq_limit.mp (d v)
  choose n t using b
  exact ⟨n,((continuous_subtype_val.tendsto _).comp e).congr
    fun i=>by rw [h,t];rfl⟩

open Tempered
theorem simultaneously {E I A:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [SecondCountableTopology E] [LocallyCompactSpace E]
    [Fintype I] [Nonempty A]
    (μ:Measure E) (D:Law) (z:I→D.Ω→(SchwartzMap E ℝ→L[ℝ] ℝ))
    (r:∀ i ω,Stable μ (z i ω)) (J:A→I→SchwartzMap E ℝ)
    (h:∀ a,∀ᵐ ω ∂D.μ,∑ i,z i ω (J a i)=0):
    ∀ᵐ ω ∂D.μ,∀ a,∑ i,z i ω (J a i)=0:=by
  obtain ⟨q,b⟩:=sequence_in_range (fun a i=>note μ (J a i))
  filter_upwards [ae_all_iff.mpr (fun n=>h (q n))] with ω u
  intro a
  obtain ⟨n,p⟩:=b a
  have t:Tendsto (fun j=>∑ i,z i ω (J (q (n j)) i)) atTop (𝓝 (∑ i,z i ω (J a i))):=
    tendsto_finset_sum _ fun i _=>r i ω _ _ (tendsto_pi_nhds.mp p i)
  exact tendsto_nhds_unique t (tendsto_const_nhds.congr (fun j=>(u (n j)).symm))


end UV.PhotonLimit
