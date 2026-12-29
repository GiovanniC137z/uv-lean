import UV.PhotonLimitTape

/-! Joint extraction with preserved bounds on discarded L² tails. This permits a second extraction in the volume without losing the covariance comparisons. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


abbrev Basis:=C(Tape,ℝ)

theorem countable (D:ℕ→Law) (u:∀ n,ℕ→(D n).H) (b:ℕ→ℝ)
    (h:∀ n i,Tail (D n) (u n i) (b i)):
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ P:Law,∃ C:Chart (D ∘ r) P Basis,∃ x:ℕ→P.H,
      ∀ i,C.Match (fun n=>u (r n) i) (x i) ∧ Tail P (x i) (b i):=by
  choose k m a using fun n=>record_tape (D n) (u n) b (h n)
  obtain ⟨r,s,P,j,p,t⟩:=subsequence D m
  let C:Chart (D ∘ r) P Basis:=⟨fun n=>read (D (r n)) (m (r n)),read P p,t⟩
  have v (i:ℕ):C.Covered (fun n=>u (r n) i):=by
    intro ε e
    obtain ⟨z,g⟩:=((vanish (b i)).eventually (gt_mem_nhds e)).exists
    exact ⟨channel i z,fun n=>(a (r n) i z).trans g.le⟩
  choose x l using fun i=>(v i).realize
  refine ⟨r,s,P,C,x,fun i=>⟨l i,tail_of_record p i (fun z=>?_)⟩⟩
  exact le_of_tendsto' ((l i).distance (C.basic (channel i z))) (fun n=>a (r n) i z)

theorem extract {I:Type} (D:ℕ→Law) (u:∀ n,I→(D n).H) (a:ℕ→I) (b:ℕ→ℝ)
    (h:∀ n i,Tail (D n) (u n (a i)) (b i))
    (d:∀ z:I,∀ ε:ℝ,0<ε→∃ i,∀ n,dist (u n z) (u n (a i))≤ε):
    ∃ r:ℕ→ℕ,StrictMono r ∧ ∃ P:Law,∃ C:Chart (D ∘ r) P Basis,∃ x:I→P.H,
      (∀ i,C.Match (fun n=>u (r n) i) (x i)) ∧ (∀ i,Tail P (x (a i)) (b i)):=by
  obtain ⟨r,s,P,C,y,t⟩:=countable D (fun n i=>u n (a i)) b h
  have v (z:I):C.Covered (fun n=>u (r n) z):=by
    refine Chart.Covered.approx fun ε e=>?_
    obtain ⟨i,g⟩:=d z ε e
    exact ⟨_,(t i).1.covers,fun n=>g (r n)⟩
  choose x g using fun z=>(v z).realize
  refine ⟨r,s,P,C,x,g,fun i=>?_⟩
  have e:=tendsto_nhds_unique ((g (a i)).distance (t i).1)
    (tendsto_const_nhds (x:=(0:ℝ)) |>.congr fun n=>(dist_self _).symm)
  rw [dist_eq_zero.mp e]
  exact (t i).2


end UV.PhotonLimit
