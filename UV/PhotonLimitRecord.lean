import UV.PhotonLimitRead

/-! Every bounded continuous coordinate of a compact recording converges along the same subsequence, in moments and in its Weyl expectation. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
variable {K:Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open SlabPhoton.Vacuum

theorem record {D:ℕ→Law} {P:Law} {k:∀ i,(D i).Ω→K} {j:P.Ω→K}
    (m:∀ i,Measurable (k i)) (p:Measurable j)
    (h:∀ f:C(K,ℝ),Tendsto (fun n=>∫ z,f z ∂(D n).μ.map (k n))
      atTop (𝓝 (∫ z,f z ∂P.μ.map j))) (f:C(K,ℝ)):
    Tracks (D:=D) (fun n=>read (D n) (m n) f) (read P p f):=by
  haveI a (n:ℕ):IsProbabilityMeasure ((D n).μ.map (k n)):=
    Measure.isProbabilityMeasure_map (m n).aemeasurable
  haveI b:IsProbabilityMeasure (P.μ.map j):=Measure.isProbabilityMeasure_map p.aemeasurable
  constructor
  · simp only [Law.mean]
    have e (B:Law) {s:B.Ω→K} (d:Measurable s):
        (∫ w,read B d f w ∂B.μ)=(∫ z,f z ∂B.μ.map s):=pull B d f continuous_id
    simp_rw [e]
    exact h f
  · have e (B:Law) {s:B.Ω→K} (d:Measurable s):
        ‖read B d f‖=√(∫ z,f z^2 ∂B.μ.map s):=by
      rw [←pull B d f (show Continuous (fun x:ℝ=>x^2) by fun_prop),←B.l2,
        Real.sqrt_sq (norm_nonneg _)]
    simp_rw [e]
    exact (h ⟨_,f.continuous.pow 2⟩).sqrt
  simp only [Law.weyl]
  simp_rw [pull _ _ f character_cont]
  exact complex_limit h (character_cont.comp f.continuous)

theorem subsequence [T2Space K] [SecondCountableTopology K] (D:ℕ→Law) {k:∀ i,(D i).Ω→K}
    (m:∀ i,Measurable (k i)):
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ P:Law,∃ j:P.Ω→K,∃ p:Measurable j,
      ∀ f:C(K,ℝ),Tracks (D:=D ∘ r) (fun n=>read (D (r n)) (m (r n)) f) (read P p f):=by
  haveI a (n:ℕ):IsProbabilityMeasure ((D n).μ.map (k n)):=
    Measure.isProbabilityMeasure_map (m n).aemeasurable
  obtain ⟨r,s,ν,u,h⟩:=sequential (fun n=>(D n).μ.map (k n))
  let P:Law:=⟨K,_,ν,u⟩
  have p:Measurable (α:=P.Ω) (β:=K) id:=measurable_id
  refine ⟨r,s,P,id,p,record (D:=D ∘ r) (fun n=>m (r n)) p ?_⟩
  have e:P.μ.map (id:P.Ω→K)=ν:=Measure.map_id
  rw [e]
  exact h


end UV.PhotonLimit
