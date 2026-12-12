import UV.PairSourceMatch
import UV.NextThermalPairSourceGraphs

/-! Retain the actual oscillator choices and remaining times when
recovering a positional graph from a nonzero term of the physical
source. Equal mode labels are allowed at distinct input positions. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open UV.FermionWick
open scoped NNReal
open private UV.ThermalPair.PhotonTrace.partnerLists from UV.PairSourceMatch

private theorem labelled_partners {α γ : Type*} (f : α → γ) (k : ℕ) (l : List α) :
    CurvatureWick.matchings k (l.map f) =
      (CurvatureWick.matchings k l).map (fun es => es.map (Prod.map f f)) := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      rw [List.map_cons,CurvatureWick.matchings,CurvatureWick.matchings,
        List.zipIdx_map,List.flatMap_map,List.map_flatMap]
      apply congrArg (List.flatMap · l.zipIdx)
      funext q
      simp only [Prod.map,Function.comp_def,id_eq,List.eraseIdx_map,ih,List.map_map,List.map_cons]

private theorem sharp_word_colors {n : ℕ} (a : Fin n → TimedReadout) {l : List Timed}
    (hl : l ∈ sharpWords (List.ofFn a)) :
    ∃ b : Fin n → Bool, l=sharpAssignment a b := by
  induction n generalizing l with
  | zero =>
    simp only [List.ofFn_zero,sharpWords,List.mem_singleton] at hl
    exact ⟨Fin.elim0,by simp [hl,sharpAssignment]⟩
  | succ n ih =>
    rw [List.ofFn_succ,sharpWords] at hl
    have add (c : Bool) (w : List Timed)
        (h : w∈sharpWords (List.ofFn (fun i => a i.succ))) :
        ∃ b : Fin (n+1) → Bool, ((c,(a 0).1),(a 0).2)::w=sharpAssignment a b := by
      obtain ⟨b,rfl⟩ := ih (fun i => a i.succ) h
      refine ⟨Fin.cons c b,?_⟩
      unfold sharpAssignment
      rw [List.ofFn_succ (f:=fun i => ((Fin.cons c b i,(a i).1),(a i).2))]
      rfl
    rcases List.mem_append.mp hl with h|h
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact add false w hw
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact add true w hw

/-- The positional partner list recovers the ordered pair of stamped
letters of every edge in any sharp assignment of the physical source. -/
theorem timed_source_positions {n : ℕ} (j : Fin n → MaxwellMode)
    (u : Fin n → ℝ≥0) (l : List Timed)
    (hl : l∈sharpWords (List.ofFn (fun i => (j i,u i)))) (es : List (Edge Timed))
    (he : es∈matchings l.length (CARTrace.singles (stamp l))) :
    ∃ (b : Fin n → Bool) (q : Fin (wilsonWickPartnerLists n).length),
      l=List.ofFn (fun i => ((b i,j i),u i)) ∧
      let t := fun i => ((b i,j i),remainingTime n u i)
      es.map (fun e => (e.first,e.second)) =
        ((wilsonWickPartnerLists n).get q).map (Prod.map t t) := by
  obtain ⟨b,rfl⟩ := sharp_word_colors _ hl
  let t := fun i => ((b i,j i),remainingTime n u i)
  have hmap := List.mem_map_of_mem (f:=fun ps : List (Edge Timed) =>
    ps.map (fun e => (e.first,e.second))) he
  rw [UV.ThermalPair.PhotonTrace.partnerLists] at hmap
  simp only [sharpAssignment,List.length_ofFn,stamp_colored_word] at hmap
  change _ ∈ CurvatureWick.matchings n (List.ofFn t) at hmap
  have eq := labelled_partners t n (List.ofFn (fun i : Fin n => i))
  rw [List.map_ofFn] at eq
  change CurvatureWick.matchings n (List.ofFn t) =
      (wilsonWickPartnerLists n).map (fun ps => ps.map (Prod.map t t)) at eq
  rw [eq] at hmap
  obtain ⟨ps,hps,hread⟩ := List.mem_map.mp hmap
  obtain ⟨q,rfl⟩ := List.mem_iff_get.mp hps
  exact ⟨b,q,rfl,hread.symm⟩

theorem timed_source_edge_nonzero {n : ℕ} (β d : ℝ) (j : Fin n → MaxwellMode)
    (u : Fin n → ℝ≥0) (b : Fin n → Bool) (es : List (Edge Timed))
    (ps : List (Fin n × Fin n))
    (read : let t := fun i => ((b i,j i),remainingTime n u i)
            es.map (fun e => (e.first,e.second))=ps.map (Prod.map t t))
    (nz : unsignedAmplitude (timedContraction β d) es≠0) :
    ∀ e∈ps, j e.1=j e.2 ∧ b e.1≠b e.2 := by
  intro e he
  let t := fun i => ((b i,j i),remainingTime n u i)
  have h : (t e.1,t e.2) ∈ es.map (fun a => (a.first,a.second)) := by
    rw [read]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨a,ha,hae⟩ := List.mem_map.mp h
  have nn : timedContraction β d (t e.1) (t e.2) ≠ 0 := by
    intro hz
    apply nz
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨a,ha,?_⟩
    rw [(Prod.mk.inj hae).1,(Prod.mk.inj hae).2,hz]
  constructor
  · by_contra bad
    exact nn (by simp [timedContraction,thermalContraction,delta,t,bad])
  · intro bad
    exact nn (by simp [timedContraction,thermalContraction,delta,t,bad])

end UV.ThermalPair.PhotonTrace

namespace UV.ThermalPair.Smeared.Interaction.Cube
open UV.FermionWick CARTrace
open scoped NNReal

/-- A surviving term of the integrated-source graph list gives a
finite graph shape on exactly its original n insertions. The equalities
remember the modes, opposite ladder choices and physical times of each
photon edge as well as the charged permutation and endpoint owners. -/
theorem pair_source_graph_shape {n : ℕ} (β d m L κ r : ℝ) (hd : 0<d)
    (j : Fin n → MaxwellMode) (u : Fin n → ℝ) (hu : ∀ i,0≤u i)
    (a : Fin n → SharpCurrentLabel) (g : PairSourceGraph n)
    (hg : g∈pairSourceGraphs n (PhotonTrace.timedAssignment j u hu))
    (hnz : pairSourceGraphValue β d m L κ r hd j u hu a g≠0) :
    ∃ (D : PairGraphShape n n) (b : Fin n → Bool),
      let gaps := fun i => (⟨u i,hu i⟩ : ℝ≥0)
      let t := fun i => ((b i,j i),PhotonTrace.remainingTime n gaps i)
      let ps := (wilsonWickPartnerLists n).get D.2.2
      D.2.1=id ∧
      (∀ e∈g.1,D.1.val (edgeVertex true e)=edgeVertex false e) ∧
      (∀ e∈g.1,(portLetter a e.first).2=(portLetter a e.second).2) ∧
      (∀ c : PairCycle D.1,2≤Fintype.card (PairCycleVertex D.1 c)) ∧
      (∀ i,pairVertexChart D.1 (pairGraphLocation D i)=i) ∧
      g.2.1=List.ofFn (fun i => ((b i,j i),gaps i)) ∧
      g.2.2.map (fun e => (e.first,e.second))=ps.map (Prod.map t t) ∧
      (∀ e∈ps,j e.1=j e.2 ∧ b e.1≠b e.2) := by
  obtain ⟨σ,hσ,hmodes,hcycles,hpair⟩ :=
    pair_source_graph_classification β d m L κ r hd j u hu a g hg hnz
  have hword : g.2.1∈PhotonTrace.sharpWords (PhotonTrace.timedAssignment j u hu) := by
    obtain ⟨l,hl,hrest⟩ := List.mem_flatMap.mp (List.mem_product.mp hg).2
    obtain ⟨_,_,he⟩ := List.mem_map.mp hrest
    rw [←he]
    exact hl
  let gaps := fun i => (⟨u i,hu i⟩ : ℝ≥0)
  obtain ⟨b,q,hb,hq⟩ := PhotonTrace.timed_source_positions j gaps _ hword _ hpair
  have nn : PhotonTrace.unsignedAmplitude (PhotonTrace.timedContraction β d) g.2.2≠0 := by
    intro hz
    apply hnz
    simp only [pairSourceGraphValue,photonSourceGraphValue,hz,mul_zero]
  exact ⟨(σ,id,q),b,rfl,hσ,hmodes,hcycles,pair_vertex_chart_covers σ,hb,hq,
    PhotonTrace.timed_source_edge_nonzero β d j gaps b _ _ hq nn⟩

end UV.ThermalPair.Smeared.Interaction.Cube
