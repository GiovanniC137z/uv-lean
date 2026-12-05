import UV.ThermalPairChargedOrbits
import UV.ThermalPairGraphUniform
import UV.ThermalPairGraphContinuum
import UV.ThermalPairRoutedGraphTime
import UV.ContinueCompressedModesFockGraphs

/-! Finite positional graph shapes of the physical pair-current expansion.
Every surviving charged matching determines its cycle quotient. Photon
partners remain arbitrary labelled perfect matchings, including parallel
edges and sewings within a charged cycle. -/

noncomputable section
open Classical Real MeasureTheory UV.SectorPlane Filter
open scoped Topology RealInnerProductSpace

namespace UV.ThermalPair.Smeared.Interaction.Cube
open UV.FermionWick CARTrace

/-- A permutation extracted from a surviving physical charged matching.
The cycle condition is a property of the derived permutation, rather than
an assumed lower bound on a loop integral. -/
def PairPermutation (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, σ i ≠ i ∧ Even (Function.minimalPeriod σ i)}

instance pairPermutationFintype (n : ℕ) : Fintype (PairPermutation n) := by
  unfold PairPermutation
  infer_instance

abbrev PairCycle {n : ℕ} (σ : PairPermutation n) := UV.FermionWick.Cycle σ.val
abbrev PairCycleVertex {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :=
  UV.FermionWick.CycleVertex σ.val c

theorem pair_cycle_card_two {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :
    2 ≤ Fintype.card (PairCycleVertex σ c) := by
  let i : PairCycleVertex σ c := ⟨c.out,Quotient.out_eq _⟩
  let j : PairCycleVertex σ c := UV.FermionWick.cycleStep σ.val c i
  have hne : i ≠ j := by
    intro he
    have he' := congrArg Subtype.val he
    exact (σ.property i.val).1 he'.symm
  exact Nat.succ_le_of_lt (Fintype.one_lt_card_iff.mpr ⟨i,j,hne⟩)

def pairCycleTail {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) : ℕ :=
  Fintype.card (PairCycleVertex σ c)-2

theorem pair_cycle_tail_add_two {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :
    pairCycleTail σ c+2=Fintype.card (PairCycleVertex σ c) :=
  Nat.sub_add_cancel (pair_cycle_card_two σ c)

/-- Distinct positional vertices give distinct charged-line slots, even
when all physical mode labels happen to coincide. -/
def pairCycleChart {n : ℕ} (σ : PairPermutation n) (c : PairCycle σ) :
    Fin (pairCycleTail σ c+2) ≃ PairCycleVertex σ c :=
  (finCongr (pair_cycle_tail_add_two σ c)).trans (Fintype.equivFin _).symm

def pairVertexChart {n : ℕ} (σ : PairPermutation n) :
    ((c : PairCycle σ) × Fin (pairCycleTail σ c+2)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (pairCycleChart σ)).trans
    (Equiv.sigmaFiberEquiv (UV.FermionWick.cycleClass σ.val))

theorem pair_vertex_chart_covers {n : ℕ} (σ : PairPermutation n) (i : Fin n) :
    pairVertexChart σ ((pairVertexChart σ).symm i)=i :=
  (pairVertexChart σ).apply_symm_apply i

theorem pair_cycle_vertex_count {n : ℕ} (σ : PairPermutation n) :
    (∑ c : PairCycle σ,(pairCycleTail σ c+2))=n := by
  have h := Fintype.card_congr (pairVertexChart σ)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

/-- All shapes at a fixed order form a finite type. The internal photon
owners may be arbitrary source positions; the perfect matching supplies
one edge per pair and retains every positional multiplicity. -/
abbrev PairGraphShape (n p : ℕ) :=
  PairPermutation n × (Fin p → Fin n) × Fin (wilsonWickPartnerLists p).length

def pairGraphLocation {n p : ℕ} (D : PairGraphShape n p) (j : Fin p) :=
  (pairVertexChart D.1).symm (D.2.1 j)

def pairGraphNetwork {n p : ℕ} (D : PairGraphShape n p) :=
  momentumWickNetwork (pairGraphLocation D) D.2.2

def pairGraphMarks {n p : ℕ} (D : PairGraphShape n p) :=
  momentumWickMarks (pairGraphLocation D) D.2.2

/-- Every nonzero charged term of the actual physical Wick expansion,
combined with any photon partner list, lies in the finite graph family. -/
theorem physical_matching_shape {n p : ℕ} (a : Fin n → SharpCurrentLabel) (β d m : ℝ)
    (es : List (Edge (CurrentPort n))) (matching : es ∈ chargedMatchings n)
    (nz : FermionWick.amplitude (fun x y => thermalContraction β d m (portLetter a x) (portLetter a y)) es ≠ 0)
    (owner : Fin p → Fin n) (j : Fin (wilsonWickPartnerLists p).length) :
    ∃ D : PairGraphShape n p,
      D.2.1=owner ∧ D.2.2=j ∧
      (∀ e∈es,D.1.val (edgeVertex true e)=edgeVertex false e) ∧
      (∀ e∈es,(portLetter a e.first).2=(portLetter a e.second).2) ∧
      (∀ c : PairCycle D.1,2≤Fintype.card (PairCycleVertex D.1 c)) ∧
      (∀ i : Fin p,pairVertexChart D.1 (pairGraphLocation D i)=owner i) := by
  obtain ⟨σ,hmap,hmode,hcycle⟩ := charged_matching_cycles a β d m es matching nz
  let D : PairGraphShape n p :=
    (⟨σ,fun i => ⟨(hcycle i).2.1,(hcycle i).2.2.2⟩⟩,owner,j)
  exact ⟨D,rfl,rfl,hmap,hmode,pair_cycle_card_two D.1,
    fun i => pair_vertex_chart_covers D.1 (owner i)⟩

/-- No photon topology is excluded: the constructed network retains all
original partner endpoints and exactly half as many edges as marks. -/
theorem physical_shape_photon_partners {n p : ℕ} (D : PairGraphShape n p) :
    ((CurvatureWick.endpoints ((wilsonWickPartnerLists p).get D.2.2)).map (pairGraphLocation D)).Perm
      (List.ofFn (pairGraphLocation D)) ∧
      ((wilsonWickPartnerLists p).get D.2.2).length*2=p :=
  momentum_wick_endpoints (pairGraphLocation D) D.2.2

/-- Each admitted connected shape obtains its actual conserved momentum
chart and a full absolute graph sum. Both half-integer orientations of
all charged lines are allowed. -/
theorem physical_shape_routed_absolute {n p : ℕ} (D : PairGraphShape n p)
    (root : PairCycle D.1)
    (x : (c : PairCycle D.1) → Fin (pairCycleTail D.1 c+2) → Graph.Transfer)
    (hs : ∑ c,∑ i,x c i=0)
    (rev : (c : PairCycle D.1) → Fin (pairCycleTail D.1 c+2) → Bool)
    (connected : (pairGraphNetwork D).Connected Finset.univ)
    {t d r u m : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    let G := pairGraphNetwork D
    let M := pairGraphMarks D
    let b := fun c => ∑ i,x c i
    ∃ T,G.IsSpanningTree T ∧
      Nonempty ((MomentumNetwork.Chords T → Graph.Transfer) ≃ {q // G.boundary Finset.univ q=b}) ∧
      (∀ q c a,a+M.translation G (G.route T b q) x c (Fin.last (pairCycleTail D.1 c+2))=
        a+M.translation G (G.route T b q) x c 0) ∧
      Summable (fun z => ‖Graph.amplitude G T b (Graph.markedCycles G M T x rev) t d r u m z‖) :=
  Graph.connected_wick_graph (pairGraphLocation D) D.2.2 root x hs rev connected ht hd hr hu hm

end UV.ThermalPair.Smeared.Interaction.Cube
