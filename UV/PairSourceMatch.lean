import UV.NextThermalPairPhotonGrouping
import UV.NextThermalPairFiniteGraphs

/-! The thermal photon recurrence and the graph routing use exactly the
same ordered list of labelled partners. The CAR-style enumeration carries
a sign field that the boson amplitude ignores. Forgetting that field
preserves the entire list, including multiplicities and orientation. -/

noncomputable section
namespace UV.ThermalPair.PhotonTrace
open UV.FermionWick
open scoped NNReal

private theorem cuts_zip {α : Type*} (l : List α) :
    cuts (CARTrace.singles l) =
      l.zipIdx.map (fun q => ⟨q.1,CARTrace.singles (l.eraseIdx q.2),(-1:ℤ)^q.2⟩) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [show CARTrace.singles (x::l)=Block.one x::CARTrace.singles l from rfl,
      cuts,ih,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def]
    simp [CARTrace.singles,pow_succ,List.eraseIdx_cons_succ]

private theorem partnerLists {α : Type*} (k : ℕ) (l : List α) :
    (matchings k (CARTrace.singles l)).map (fun ps => ps.map (fun e => (e.first,e.second))) =
      CurvatureWick.matchings k l := by
  induction k generalizing l with
  | zero => cases l <;> rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons x l =>
      rw [show CARTrace.singles (x::l)=Block.one x::CARTrace.singles l from rfl,
        matchings,successors,cuts_zip,List.map_flatMap,List.flatMap_map,List.flatMap_map,
        CurvatureWick.matchings]
      apply congrArg (List.flatMap · l.zipIdx)
      funext q
      rw [←ih]
      simp only [List.map_map,Function.comp_def,List.map_cons]

/-- Equality as lists of lists, before summing or identifying any
positions with equal photon mode labels. -/
theorem photon_position_partner_lists (p : ℕ) :
    (photonPositionMatchings p).map (fun ps => ps.map (fun e => (e.first,e.second))) =
      wilsonWickPartnerLists p :=
  partnerLists p (List.ofFn (fun i : Fin p => i))

theorem photon_position_partner {p : ℕ} (ps : List (Edge (Fin p)))
    (hp : ps ∈ photonPositionMatchings p) :
    ∃ j : Fin (wilsonWickPartnerLists p).length,
      (wilsonWickPartnerLists p).get j=ps.map (fun e => (e.first,e.second)) := by
  apply List.mem_iff_get.mp
  rw [←photon_position_partner_lists]
  exact List.mem_map.mpr ⟨ps,hp,rfl⟩

/-- Physical magnetic pair weight at the times of the two original
insertions. The two ladder assignments at both ends are summed here. -/
def sourcePhotonPair {p : ℕ} (β d r : ℝ) (a : Fin p → MaxwellMode)
    (u : Fin p → ℝ≥0) (e : Fin p × Fin p) : ℂ :=
  ((magneticAmplitude d r (a e.1):ℂ)*(magneticAmplitude d r (a e.2):ℂ))*
    (∑ b : Bool,∑ c : Bool,timedContraction β d
      ((b,a e.1),remainingTime p u e.1) ((c,a e.2),remainingTime p u e.2))

/-- The actual readout at the original gaps is the graph partner sum,
with no additional degeneracy factor. -/
theorem source_photon_partner_expansion {p : ℕ} (β d r : ℝ) (a : Fin p → MaxwellMode)
    (u : Fin p → ℝ≥0) :
    readoutWick β d r (List.ofFn (fun i => (a i,u i))) =
      ((wilsonWickPartnerLists p).map
        (fun es => (es.map (sourcePhotonPair β d r a u)).prod)).sum := by
  rw [readout_wick_grouped,←photon_position_partner_lists,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ps _
  simp only [Function.comp_def,List.map_map]
  conv_rhs => rw [←List.ofFn_get ps,List.map_ofFn,List.prod_ofFn]
  rfl

end UV.ThermalPair.PhotonTrace

namespace UV.ThermalPair.Smeared.Interaction.Cube
open UV.FermionWick CARTrace

/-- Both matchings are drawn from the source expansion. The graph shape
retains the charged contraction map, every original photon edge, and all
positional owners, even for repeated modes and self-sewings. -/
theorem physical_source_matching_shape {n p : ℕ} (a : Fin n → SharpCurrentLabel) (β d m : ℝ)
    (es : List (Edge (CurrentPort n))) (matching : es ∈ chargedMatchings n)
    (nz : FermionWick.amplitude (fun x y => thermalContraction β d m (portLetter a x) (portLetter a y)) es ≠ 0)
    (owner : Fin p → Fin n) (ps : List (Edge (Fin p))) (hp : ps ∈ PhotonTrace.photonPositionMatchings p) :
    ∃ D : PairGraphShape n p,
      D.2.1=owner ∧ (wilsonWickPartnerLists p).get D.2.2=ps.map (fun e => (e.first,e.second)) ∧
      (∀ e∈es,D.1.val (edgeVertex true e)=edgeVertex false e) ∧
      (∀ e∈es,(portLetter a e.first).2=(portLetter a e.second).2) ∧
      (∀ c : PairCycle D.1,2≤Fintype.card (PairCycleVertex D.1 c)) ∧
      (∀ i : Fin p,pairVertexChart D.1 (pairGraphLocation D i)=owner i) := by
  obtain ⟨j,hj⟩ := PhotonTrace.photon_position_partner ps hp
  obtain ⟨D,howner,hindex,rest⟩ := physical_matching_shape a β d m es matching nz owner j
  exact ⟨D,howner,hindex.symm ▸ hj,rest⟩

end UV.ThermalPair.Smeared.Interaction.Cube
