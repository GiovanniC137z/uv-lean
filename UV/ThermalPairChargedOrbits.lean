import UV.ThermalPairCARMatchings
import UV.ThermalPairSharpCurrentWick
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Charged loop incidence for the actual pair vertices. The two slots
are distinguished by their position in the vertex. A surviving edge
joins the first slot of one vertex to the second slot of another. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open UV.FermionWick CARTrace
open scoped NNReal

abbrev CurrentPort (n : ℕ) := Fin n × Bool

def currentPorts {n : ℕ} (vs : List (Fin n)) : List (CurrentPort n) :=
  vs.flatMap fun v => [(v,true),(v,false)]

def portLetter {n : ℕ} (a : Fin n → SharpCurrentLabel) (x : CurrentPort n) : Letter :=
  if x.2 then (sharpCurrentLetters (a x.1)).1 else (sharpCurrentLetters (a x.1)).2

def orderedVertices (n : ℕ) := List.ofFn (fun i : Fin n => i)

private theorem port_letters {n : ℕ} (a : Fin n → SharpCurrentLabel) (u : Fin n → ℝ) (hu : ∀ i, 0≤u i) :
    (currentPorts (orderedVertices n)).map (portLetter a) = (sharpCurrentTimes a u hu).map Prod.fst := by
  let tag := fun i => ((a i,⟨u i,hu i⟩) : SharpCurrentLabel × ℝ≥0)
  have tagged : List.ofFn tag = (orderedVertices n).map tag := by rw [orderedVertices,List.map_ofFn]; rfl
  unfold sharpCurrentTimes currentPorts
  rw [tagged,List.flatMap_map]
  simp only [List.map_flatMap,List.map_cons,List.map_nil]
  rfl

private theorem port_count {n : ℕ} (vs : List (Fin n)) : (currentPorts vs).length = 2*vs.length := by
  induction vs with
  | nil => rfl
  | cons x l ih =>
    change ((x,true)::(x,false)::currentPorts l).length = 2*(x::l).length
    simp only [List.length_cons,ih]
    omega

def chargedMatchings (n : ℕ) :=
  matchings (2*n) (singles (currentPorts (orderedVertices n)))

/-- The Wick term in the physical finite-order coefficient is an explicit
sum over the labelled signed matchings of its two slots per vertex. -/
theorem sharp_current_matchings {β d m L κ r : ℝ} (hd : 0<d) {n : ℕ} (j : Fin n → MaxwellMode)
    (a : Fin n → SharpCurrentLabel) (u : Fin n → ℝ) (hu : ∀ i, 0≤u i) :
    let w := sharpCurrentTimes a u hu
    let c := fun x y => thermalContraction β d m (portLetter a x) (portLetter a y)
    chargedWickTerm β d m L κ r hd j u hu a =
      (∏ i,sharpCurrentScalar hd L κ r (j i) (a i)) *
        ((partition β d m:ℂ) * (phases d m w * ((chargedMatchings n).map (FermionWick.amplitude c)).sum)) := by
  intro w c
  have ports := port_letters a u hu
  have len := congrArg List.length ports
  simp only [List.length_map,port_count,orderedVertices,List.length_ofFn] at len
  have even : Even (currentPorts (orderedVertices n)).length := by
    rw [port_count]
    exact ⟨_,two_mul _⟩
  have expansion := wick_labelled_matchings β d m (portLetter a) (2*n)
    (currentPorts (orderedVertices n)) even
  change _ * (_ * (_ * wickValue β d m (sharpCurrentTimes a u hu).length ((sharpCurrentTimes a u hu).map Prod.fst))) = _
  rw [←ports,←len,expansion]
  rfl

private theorem species_ne (s t : Fin 2) (p q : UV.SectorPlane.OrderedHopWinding) :
    ((s.castAdd 2,p) : PairFermionMode) ≠ (Fin.natAdd 2 t,q) := by
  intro eq
  have e := congrArg (fun z : PairFermionMode => (z.1:ℕ)) eq
  change (s:ℕ) = 2+(t:ℕ) at e
  omega

private theorem edge_rules {n : ℕ} (a : Fin n → SharpCurrentLabel) (x y : CurrentPort n)
    (h : delta (portLetter a x) (portLetter a y) ≠ 0) :
    x.2 ≠ y.2 ∧ (a x.1).1.2 ≠ (a y.1).1.2 ∧ (portLetter a x).2 = (portLetter a y).2 := by
  by_cases eq : (portLetter a x).1 ≠ (portLetter a y).1 ∧ (portLetter a x).2 = (portLetter a y).2
  · refine ⟨?_,?_,eq.2⟩
    · intro h
      have agree := eq.2
      have opp := eq.1
      cases u : (a x.1).1.2 <;> cases v : (a y.1).1.2 <;> cases b : x.2 <;>
        simp only [portLetter,sharpCurrentLetters,u,v,←h,b,Bool.false_eq_true,if_false,if_true] at agree opp
      all_goals first | exact opp rfl | exact species_ne _ _ _ _ agree | exact species_ne _ _ _ _ agree.symm
    · have pol (z : CurrentPort n) : (portLetter a z).1 = (a z.1).1.2 := by
        cases h : (a z.1).1.2 <;> cases k : z.2 <;> simp [portLetter,sharpCurrentLetters,h,k]
      simpa only [pol] using eq.1
  · simp [delta,eq] at h

def edgeVertex {n : ℕ} (p : Bool) (e : Edge (CurrentPort n)) : Fin n :=
  if e.first.2 = p then e.first.1 else e.second.1

private def chosen {n : ℕ} (p : Bool) (x : CurrentPort n) : Option (Fin n) :=
  if x.2 = p then some x.1 else none

private theorem ports_cover {n : ℕ} (vs : List (Fin n)) (p : Bool) :
    (currentPorts vs).filterMap (chosen p) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change ([(v,true),(v,false)]++currentPorts vs).filterMap (chosen p) = _
    rw [List.filterMap_append,ih]
    cases p <;> simp [chosen]

private theorem edges_cover {n : ℕ} (es : List (Edge (CurrentPort n))) (p : Bool)
    (h : ∀ e∈es, e.first.2 ≠ e.second.2) :
    (endpoints es).filterMap (chosen p) = es.map (edgeVertex p) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have neq := h e (by simp)
    have small := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    change ([e.first,e.second] ++ endpoints es).filterMap (chosen p) = _
    rw [List.filterMap_append,small]
    cases f : e.first.2 <;> cases s : e.second.2 <;> cases p <;> simp_all [chosen,edgeVertex]

private theorem even_cycle {V : Type*} (σ : Equiv.Perm V) (color : V → Bool)
    (flip : ∀ i, color (σ i) ≠ color i) (v : V) : Even (Function.minimalPeriod σ v) := by
  have comm : Function.Semiconj color σ Bool.not := by
    intro i
    have h := flip i
    cases a : color (σ i) <;> cases b : color i <;> simp_all
  let b := color v
  have pb : Function.IsPeriodicPt Bool.not 2 b := by cases b <;> rfl
  have pos := pb.minimalPeriod_pos (by decide)
  have le := Nat.le_of_dvd (by decide : 0<2) pb.minimalPeriod_dvd
  have ne : Function.minimalPeriod Bool.not b ≠ 1 := by
    intro h
    have h' := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
    change Bool.not b = b at h'
    exact (show ∀ z : Bool, Bool.not z ≠ z by decide) b h'
  have period : Function.minimalPeriod Bool.not b = 2 := by omega
  have mapped := ((Function.isPeriodicPt_minimalPeriod σ v).map comm).minimalPeriod_dvd
  change Function.minimalPeriod Bool.not b ∣ _ at mapped
  rw [period] at mapped
  exact even_iff_two_dvd.mpr mapped

/-- Every nonzero positional matching of the physical CAR vertices
defines a permutation with no fixed point. Its directed cycles alternate
between creation and annihilation and have positive even length. -/
theorem charged_matching_cycles {n : ℕ} (a : Fin n → SharpCurrentLabel) (β d m : ℝ)
    (es : List (Edge (CurrentPort n))) (matching : es ∈ chargedMatchings n)
    (nz : FermionWick.amplitude (fun x y => thermalContraction β d m (portLetter a x) (portLetter a y)) es ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), (∀ e∈es, σ (edgeVertex true e) = edgeVertex false e) ∧
      (∀ e∈es, (portLetter a e.first).2 = (portLetter a e.second).2) ∧
      ∀ i, (a (σ i)).1.2 ≠ (a i).1.2 ∧ σ i ≠ i ∧ 2 ≤ Function.minimalPeriod σ i ∧ Even (Function.minimalPeriod σ i) := by
  classical
  let c := fun x y => thermalContraction β d m (portLetter a x) (portLetter a y)
  have edge (e : Edge (CurrentPort n)) (he : e ∈ es) :
      e.first.2 ≠ e.second.2 ∧ (a e.first.1).1.2 ≠ (a e.second.1).1.2 ∧
        (portLetter a e.first).2 = (portLetter a e.second).2 := by
    apply edge_rules
    intro z
    have zero : edgeWeight c e=0 := by simp [edgeWeight,c,thermalContraction,z]
    apply nz
    exact List.prod_eq_zero (List.mem_map.mpr ⟨e,he,zero⟩)
  let vs := orderedVertices n
  have hp := matching_uses_all _ (singles (currentPorts vs)) es matching
  rw [slots_singles] at hp
  have perm (p : Bool) : (es.map (edgeVertex p)).Perm vs := by
    have h := hp.filterMap (chosen p)
    rw [edges_cover es p (fun e he => (edge e he).1),ports_cover] at h
    exact h
  have nd : vs.Nodup := List.nodup_ofFn_ofInjective Function.injective_id
  have cover (i : Fin n) : i ∈ vs := List.mem_ofFn.mpr ⟨i,rfl⟩
  let chart (p : Bool) : Fin es.length ≃ Fin n := (finCongr (List.length_map _).symm).trans
    (List.Nodup.getEquivOfForallMemList _ ((perm p).nodup_iff.mpr nd) (fun v => (perm p).mem_iff.mpr (cover v)))
  have row (p : Bool) (i : Fin es.length) : chart p i = edgeVertex p (es.get i) := by
    simp [chart,List.Nodup.getEquivOfForallMemList]
  let σ := (chart true).symm.trans (chart false)
  have maps (e : Edge (CurrentPort n)) (he : e ∈ es) : σ (edgeVertex true e) = edgeVertex false e := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    rw [←row,←row]
    exact congrArg (chart false) ((chart true).symm_apply_apply i)
  have flip (i : Fin n) : (a (σ i)).1.2 ≠ (a i).1.2 := by
    obtain ⟨j,hj⟩ := (chart true).surjective i
    let e := es.get j
    have he : e∈es := List.get_mem ..
    have head : edgeVertex true e=i := (row true j).symm.trans hj
    have diff := (edge e he).2.1
    rw [←head,maps e he]
    cases h : e.first.2 <;> simp only [edgeVertex,h,if_true,Bool.true_eq_false,Bool.false_eq_true,if_false]
    · exact diff
    · exact diff.symm
  refine ⟨σ,maps,fun e he => (edge e he).2.2,fun i => ?_⟩
  have nofix : σ i ≠ i := fun z => flip i (congrArg (fun v => (a v).1.2) z)
  have positive := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)
  have ne : Function.minimalPeriod σ i ≠ 1 := fun one => nofix (Function.minimalPeriod_eq_one_iff_isFixedPt.mp one)
  exact ⟨flip i,nofix,by omega,even_cycle σ (fun v => (a v).1.2) flip i⟩

end UV.ThermalPair.Smeared.Interaction.Cube
