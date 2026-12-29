import UV.PhotonLimitChart

/-! The mean-square completion of recorded observables retains all finite linear combinations. The limiting variables are actual elements of L² on one probability space. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
variable {D:ℕ→Law} {P:Law} {B:Type} [AddCommGroup B] [Module ℝ B]
  {u v:∀ n,(D n).H} {x y:P.H}
namespace Chart
variable (C:Chart D P B)


theorem Covered.realize {C:Chart D P B} (a:C.Covered u):∃ x:P.H,C.Match u x:=by
  let r (n:ℕ):ℝ:=1/(n+1:ℝ)
  have t:Tendsto r atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  choose b h using fun n=>a (r n) (by unfold r;positivity)
  have c:CauchySeq (fun n=>C.target (b n)):=by
    refine Metric.cauchySeq_iff.mpr fun ε e=>?_
    obtain ⟨N,l⟩:=eventually_atTop.1 (t.eventually (gt_mem_nhds (show 0<ε/2 by linarith)))
    refine ⟨N,fun n hn m hm=>lt_of_le_of_lt ?_ (show r n+r m<ε by linarith [l n hn,l m hm])⟩
    refine le_of_tendsto' ((C.basic (b n)).distance (C.basic (b m))) fun i=>?_
    exact (dist_triangle_left _ _ (u i)).trans (add_le_add (h n i) (h m i))
  obtain ⟨x,g⟩:=cauchySeq_tendsto_of_complete c
  refine ⟨x,fun ε e=>?_⟩
  obtain ⟨n,p,q⟩:=((t.eventually (gt_mem_nhds e)).and
    (Metric.tendsto_nhds.mp g ε e)).exists
  exact ⟨b n,fun i=>(h n i).trans p.le,(dist_comm ..).trans_le q.le⟩

variable {C}
theorem Covered.approx (h:∀ ε:ℝ,0<ε→∃ v:∀ n,(D n).H,C.Covered v ∧
    ∀ n,dist (u n) (v n)≤ε):C.Covered u:=by
  intro ε p
  obtain ⟨v,g,e⟩:=h (ε/2) (by linarith)
  obtain ⟨b,a⟩:=g (ε/2) (by linarith)
  exact ⟨b,fun i=>(dist_triangle _ (v i) _).trans (by linarith [e i,a i])⟩

theorem Match.sum {I:Type} (s:Finset I) (u:∀ n,I→(D n).H) (x:I→P.H)
    (h:∀ i,C.Match (fun n=>u n i) (x i)):
    C.Match (fun n=>∑ i∈s,u n i) (∑ i∈s,x i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using C.basic 0
  | @insert i s p ih=>simp only [Finset.sum_insert p];exact (h i).add ih

theorem Match.pair (h:C.Match u x) (g:C.Match v y):
    Tendsto (fun n=>⟪u n,v n⟫) atTop (𝓝 ⟪x,y⟫):=by
  have b {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b:H):
      ⟪a,b⟫=(‖a‖^2+‖b‖^2-‖a-b‖^2)/2:=by rw [norm_sub_sq_real];ring
  simp_rw [b]
  exact (((h.tracks.size.pow 2).add (g.tracks.size.pow 2)).sub
    ((h.sub g).tracks.size.pow 2)).div_const _

end Chart
end UV.PhotonLimit
