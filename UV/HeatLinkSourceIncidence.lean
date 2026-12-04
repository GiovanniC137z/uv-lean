import UV.HeatLinkSourceRouting
import UV.MarkedFourierExhaustion
import UV.WilsonFiniteGraphCycles
import UV.ContinueRoughCurvatureCycles

/-! Momentum delta functions in the Wick and Berezin expansions of a
straight-chord source. Position labels distinguish coincident photon marks. -/
noncomputable section
open Classical Finset MeasureTheory UV.SectorPlane
open UV.MarkedRoot.OrderedAction (ModeCut partnerEquiv partnerPosition)
namespace UV.HeatLinkMarks
namespace SourceIncidence

/-- Fourier covariance of an arbitrary word, including boundary Maxwell probes.
The same Gaussian drives the two signs of each reciprocal mode. -/
theorem fourier_word {b : NormalReciprocalBasis} (S : ModeCut b) {n : ℕ} (q : Fin n→S.modes)
    (v : Fin n→UnitVector OSFourSpace) :
    let law := UV.MarkedRoot.OrderedAction.fourierLaw S.modes
    let fields := fun ξ => ∏ i,S.field (q i) (v i) ξ
    let pair := fun i j => if (q i).val= -(q j).val then
      wilsonTransverseEntry (v i) (v j) ((q i).val:OSFourSpace)/‖((q i).val:OSFourSpace)‖^2 else 0
    Integrable fields law ∧ (∫ ξ,fields ξ ∂law) =
      (((UV.CurvatureWick.matchings n (List.ofFn (fun i : Fin n => i))).map
        (fun P => (P.map (fun e => pair e.1 e.2)).prod)).sum:ℝ) := by
  intro law fields pair
  have h := UV.MarkedRoot.OrderedAction.fourier_word_wick (fun i => S.block (q i))
    (fun i => S.positive (q i)) (fun k : S.modes => (k.val:OSFourSpace)) v (List.ofFn fun i : Fin n => i)
  simpa only [law,fields,pair,ModeCut.field,UV.MarkedRoot.OrderedAction.pairingSum,List.length_ofFn,
    List.map_ofFn,List.prod_ofFn,Function.comp_apply,id_eq,S.signed_covariance q v] using h

variable {n : ℕ} (P : List (Fin n×Fin n))
  (hP : P∈UV.CurvatureWick.matchings n (List.ofFn (fun i : Fin n => i)))

def pairedModes {M : Type*} [AddCommGroup M] :
    (Fin P.length→M) ≃ {q : Fin n→M // ∀ i : Fin P.length,q (P.get i).2= -q (P.get i).1} where
  toFun p := by
    let E := partnerEquiv P hP
    let a := fun t : Fin P.length × Bool => if t.2 then p t.1 else -p t.1
    refine ⟨fun j => a (E.symm j),?_⟩
    intro i
    change a (E.symm (E (i,false)))= -a (E.symm (E (i,true)))
    simp [a]
  invFun q i := q.val (P.get i).1
  left_inv p := by
    funext i
    let E := partnerEquiv P hP
    change (if (E.symm (E (i,true))).2 then p (E.symm (E (i,true))).1 else -p (E.symm (E (i,true))).1)=p i
    rw [E.symm_apply_apply]
    rfl
  right_inv q := by
    apply Subtype.ext
    funext j
    let E := partnerEquiv P hP
    obtain ⟨⟨i,flag⟩,rfl⟩ := E.surjective j
    change (if (E.symm (E (i,flag))).2 then _ else _)=q.val (E (i,flag))
    rw [E.symm_apply_apply]
    cases flag
    · exact (q.property i).symm
    · rfl

/-- A choice of unmatched external slots and a Wick matching of the remaining
occurrences determines the exact endpoint labelling of the charged words. -/
def wickLabels {G : Shape} {x : ℕ} (count : G.photons=P.length) (ports : Occurrence G≃Fin n⊕Fin x) :
    Occurrence G≃End G x :=
  ports.trans (((partnerEquiv P hP).symm.trans
    ((finCongr count.symm).prodCongr (Equiv.refl Bool))).sumCongr (Equiv.refl (Fin x)))

end SourceIncidence
namespace ChordGraph
open UV.WilsonCharge
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

/-- Complete charged mode assignments, before solving their matrix-element
transfer constraints; includes the last endpoint of an empty open chain. -/
abbrev LoopLabels (G : Shape) (b : NormalReciprocalBasis) :=
  (i : Fin G.cycles)→Fin (G.cycleLength i+1)→NormalReciprocalLattice b
abbrev ChainLabels (G : Shape) (b : NormalReciprocalBasis) :=
  (i : Fin G.openLines)→Fin (G.openLength i+1)→NormalReciprocalLattice b

def carries (p : G.PhotonModes b) (k : LoopLabels G b) (l : ChainLabels G b) :=
  (∀ i, cycleTransfers (fun j => D.step (.inl ⟨i,j⟩) p) (k i)) ∧
  ∀ i, (l i 0=D.source i) ∧ (l i (Fin.last _)=D.sink i) ∧ chainTransfers (fun j => D.step (.inr ⟨i,j⟩) p) (l i)

theorem solve_transfers (p : G.PhotonModes b) (k : LoopLabels G b) (l : ChainLabels G b) :
    D.carries p k l ↔ D.conserved p ∧
    (∀ i j,k i j=k i 0+D.closedShift p i j) ∧
    ∀ i j, l i j=routedChain (fun a => D.step (.inr ⟨i,a⟩) p) (D.source i) j := by
  have last {n : ℕ} (δ : Fin n→NormalReciprocalLattice b) :
      Fin.partialSum δ (Fin.last n)=∑ i,δ i := by simp [Fin.partialSum,List.take_of_length_le,List.sum_ofFn]
  constructor
  · rintro ⟨hc,ho⟩
    have hL i := (cycle_transfer_iff _ _).mp (hc i)
    have hO i : l i=routedChain (fun a => D.step (.inr ⟨i,a⟩) p) (D.source i) := by
      rw [←(ho i).1]
      exact chain_unique (ho i).2.2
    refine ⟨⟨fun i => (hL i).1,fun i => ?_⟩,fun i j => ?_,fun i j => congrFun (hO i) j⟩
    · have e := (congrFun (hO i) (Fin.last _)).symm.trans (ho i).2.1
      simpa only [routedChain,last] using e
    · simpa only [closedShift,routedChain,sub_eq_add_neg] using congrFun (hL i).2 j
  · rintro ⟨⟨hc,ho⟩,hL,hO⟩
    refine ⟨fun i => (cycle_transfer_iff _ _).mpr ⟨hc i,funext (hL i)⟩,fun i => ?_⟩
    have eq := funext (hO i)
    refine ⟨?_,?_,?_⟩
    · rw [eq]; simp [routedChain]
    · rw [eq]; simpa only [routedChain,last] using ho i
    · rw [eq]
      exact ((chainRoutingEquiv (fun a => D.step (.inr ⟨i,a⟩) p)) (D.source i)).property

end ChordGraph
end UV.HeatLinkMarks
