import UV.NextThermalPairFiniteGraphs
import UV.NextThermalPairBoseMatchings

/-! The full finite-order physical source coefficient, with both its CAR
and Bose Wick values replaced by their literal finite positional graph
lists. No graph expansion of the source is an input to these identities. -/

noncomputable section
open Classical Real MeasureTheory UV.SectorPlane

namespace UV.ThermalPair.Smeared.Interaction.Cube
open UV.FermionWick CARTrace

private theorem map_flatMap_sum {α γ : Type*} (l : List α) (F : α → List γ) (v : γ → ℂ) :
    ((l.flatMap F).map v).sum=(l.map (fun x => ((F x).map v).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem product_sum {α γ : Type*} (l : List α) (k : List γ)
    (f : α → ℂ) (g : γ → ℂ) :
    ((l.product k).map (fun x => f x.1*g x.2)).sum=(l.map f).sum*(k.map g).sum := by
  change (((l ×ˢ k).map (fun x => f x.1*g x.2)).sum)=_
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.product_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons,add_mul,ih]
    congr 1
    exact List.sum_map_mul_left k g (f a)

abbrev PhotonSourceGraph := List PhotonTrace.Timed × List (Edge PhotonTrace.Timed)

def photonSourceGraphs (w : List PhotonTrace.TimedReadout) : List PhotonSourceGraph :=
  (PhotonTrace.sharpWords w).flatMap (fun l =>
    (matchings l.length (singles (PhotonTrace.stamp l))).map (fun es => (l,es)))

def photonSourceGraphValue (β d : ℝ) (g : PhotonSourceGraph) : ℂ :=
  PhotonTrace.unsignedAmplitude (PhotonTrace.timedContraction β d) g.2

theorem photon_source_graphs_exact (β d r : ℝ) (w : List PhotonTrace.TimedReadout) :
    PhotonTrace.readoutWick β d r w=(PhotonTrace.readoutScale d r w:ℂ)*
      ((photonSourceGraphs w).map (photonSourceGraphValue β d)).sum := by
  rw [PhotonTrace.readout_wick_matchings,photonSourceGraphs,map_flatMap_sum]
  simp only [List.map_map,Function.comp_def,photonSourceGraphValue]

abbrev PairSourceGraph (n : ℕ) := List (Edge (CurrentPort n)) × PhotonSourceGraph

def pairSourceGraphs (n : ℕ) (w : List PhotonTrace.TimedReadout) : List (PairSourceGraph n) :=
  (chargedMatchings n).product (photonSourceGraphs w)

def pairSourceGraphValue {n : ℕ} (β d m L κ r : ℝ) (hd : 0<d)
    (j : Fin n → MaxwellMode) (u : Fin n → ℝ) (hu : ∀ i,0≤u i)
    (a : Fin n → SharpCurrentLabel) (g : PairSourceGraph n) : ℂ :=
  let w := PhotonTrace.timedAssignment j u hu
  let c := fun x y => CARTrace.thermalContraction β d m (portLetter a x) (portLetter a y)
  (∏ i,sharpCurrentScalar hd L κ r (j i) (a i))*
    ((CARTrace.partition β d m:ℂ)*(CARTrace.phases d m (sharpCurrentTimes a u hu)*
      FermionWick.amplitude c g.1)) *
    ((PhotonTrace.readoutScale d r w:ℂ)*photonSourceGraphValue β d g.2)

/-- Each sharp charged assignment in the actual magnetic source is exactly
its complete finite sum over signed CAR and unsigned Bose matchings. -/
theorem pair_source_graphs_exact {n : ℕ} (β d m L κ r : ℝ) (hd : 0<d)
    (j : Fin n → MaxwellMode) (u : Fin n → ℝ) (hu : ∀ i,0≤u i)
    (a : Fin n → SharpCurrentLabel) :
    chargedWickTerm β d m L κ r hd j u hu a*
      PhotonTrace.readoutWick β d r (PhotonTrace.timedAssignment j u hu)=
      ((pairSourceGraphs n (PhotonTrace.timedAssignment j u hu)).map
        (pairSourceGraphValue β d m L κ r hd j u hu a)).sum := by
  rw [sharp_current_matchings,photon_source_graphs_exact]
  let C := (∏ i,sharpCurrentScalar hd L κ r (j i) (a i))*
    ((CARTrace.partition β d m:ℂ)*CARTrace.phases d m (sharpCurrentTimes a u hu))
  let H := (PhotonTrace.readoutScale d r (PhotonTrace.timedAssignment j u hu):ℂ)
  let f := fun es => FermionWick.amplitude (fun x y =>
    CARTrace.thermalContraction β d m (portLetter a x) (portLetter a y)) es
  let h := photonSourceGraphValue β d
  have term (g : PairSourceGraph n) : pairSourceGraphValue β d m L κ r hd j u hu a g=
      (C*H)*(f g.1*h g.2) := by
    dsimp [pairSourceGraphValue,C,H,f,h]
    ring
  rw [List.map_congr_left (fun g _ => term g)]
  rw [List.sum_map_mul_left,pairSourceGraphs,product_sum]
  dsimp [C,H,f,h]
  ring

/-- Every surviving term of the full graph list has its actual physical
charged permutation and all mode identifications, independently of the
chosen photon matching. -/
theorem pair_source_graph_classification {n : ℕ} (β d m L κ r : ℝ) (hd : 0<d)
    (j : Fin n → MaxwellMode) (u : Fin n → ℝ) (hu : ∀ i,0≤u i)
    (a : Fin n → SharpCurrentLabel) (g : PairSourceGraph n)
    (hg : g∈pairSourceGraphs n (PhotonTrace.timedAssignment j u hu))
    (hnz : pairSourceGraphValue β d m L κ r hd j u hu a g≠0) :
    ∃ σ : PairPermutation n,
      (∀ e∈g.1,σ.val (edgeVertex true e)=edgeVertex false e) ∧
      (∀ e∈g.1,(portLetter a e.first).2=(portLetter a e.second).2) ∧
      (∀ c : PairCycle σ,2≤Fintype.card (PairCycleVertex σ c)) ∧
      g.2.2∈matchings g.2.1.length (singles (PhotonTrace.stamp g.2.1)) := by
  have parts := List.mem_product.mp hg
  obtain ⟨l,hl,hrest⟩ := List.mem_flatMap.mp parts.2
  obtain ⟨es,hes,heq⟩ := List.mem_map.mp hrest
  have hph : g.2.2∈matchings g.2.1.length (singles (PhotonTrace.stamp g.2.1)) := by
    rw [←heq]
    exact hes
  have hn : FermionWick.amplitude (fun x y =>
      CARTrace.thermalContraction β d m (portLetter a x) (portLetter a y)) g.1≠0 := by
    intro hz
    apply hnz
    simp only [pairSourceGraphValue,hz,mul_zero,zero_mul]
  obtain ⟨σ,hmap,hmode,hcycle⟩ := charged_matching_cycles a β d m g.1 parts.1 hn
  let S : PairPermutation n := ⟨σ,fun i => ⟨(hcycle i).2.1,(hcycle i).2.2.2⟩⟩
  exact ⟨S,hmap,hmode,pair_cycle_card_two S,hph⟩

set_option maxHeartbeats 700000 in
/-- The actual full integrated physical coefficient at every finite order
is the mode sum of the charged-momentum sum of this explicit finite graph
list. Positional Wick signs and multiplicities are unchanged. -/
theorem cube_standing_integrated_graphs {L m κ r β : ℝ} (hL : 0<L) (hm : 0<m)
    (hκ : 0<κ) (hr : 0<r) (hβ : 0<β)
    (T : OccupationDynamics (2*π/L) m β 0) (K : CARTrace.Op) :
    let d := 2*π/L
    let hd : 0<d := div_pos (by positivity) hL
    let v := standingMode hd L
    let W := projectedInteraction (V := L^3) hd (pow_pos hL 3) hκ hr 1
      (position L) direction v (standing_modes_orthonormal hd hL)
    let U := occupationInFreeBasis T hd hm hβ
    (∀ i,K (U.basis i)=((sqrt (1+(U.energy i+U.cost)))⁻¹:ℝ) •
      W ⟨U.basis i,U.photon (U.eigen i).choose⟩) →
    ∀ n : ℕ,
      let F := fun (j : Fin n → MaxwellMode) (u : Fin n → ℝ) =>
        if hu : u∈Duhamel.simplex n β then
          ∑' a,((pairSourceGraphs n (PhotonTrace.timedAssignment j u (fun i => (hu.1 i).le))).map
            (pairSourceGraphValue β d m L κ r hd j u (fun i => (hu.1 i).le) a)).sum
        else 0
      Summable (fun j => ∫ u in Duhamel.simplex n β,‖F j u‖) ∧
        (∫ u in Duhamel.simplex n β,Duhamel.diagonalTrace U.basis
          (Duhamel.insertionWord (fun s => K.comp (occupationGraphHeat U s)) (occupationHeat U) β u))=
          ∑' j,∫ u in Duhamel.simplex n β,F j u := by
  classical
  intro d hd v W U cols n F
  have result := cube_standing_integrated_both_wick hL hm hκ hr hβ T K cols n
  have eq (j : Fin n → MaxwellMode) (u : Fin n → ℝ) :
      (if hu : u∈Duhamel.simplex n β then
        (∑' a,chargedWickTerm β d m L κ r hd j u (fun i => (hu.1 i).le) a)*
          PhotonTrace.readoutWick β d r (PhotonTrace.timedAssignment j u (fun i => (hu.1 i).le))
        else 0)=F j u := by
    dsimp only [F]
    split_ifs with hu
    · simp_rw [←pair_source_graphs_exact,tsum_mul_right]
    · rfl
  let H := fun (j : Fin n → MaxwellMode) (u : Fin n → ℝ) =>
    if hu : u∈Duhamel.simplex n β then
      (∑' a,chargedWickTerm β d m L κ r hd j u (fun i => (hu.1 i).le) a)*
        PhotonTrace.readoutWick β d r (PhotonTrace.timedAssignment j u (fun i => (hu.1 i).le))
    else 0
  change Summable (fun j => ∫ u in Duhamel.simplex n β,‖H j u‖) ∧
    _=∑' j,∫ u in Duhamel.simplex n β,H j u at result
  have hHF : H=F := funext (fun j => funext (fun u => eq j u))
  rw [hHF] at result
  exact result

end UV.ThermalPair.Smeared.Interaction.Cube
