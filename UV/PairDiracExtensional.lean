import UV.PairDiracCoefficients

/-! A labelled coefficient only depends on source data at its
own labels. This permits changing one transfer, including to zero,
without a distinctness assumption on the other modes. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {ι : Type} [DecidableEq ι] {S M N : Finset ι}
    {u q r : ι → Momentum} {z : Line} {cs : List Bool}

theorem jet_local (hm : ∀ i∈S, i∈M ↔ i∈N) (hq : ∀ i∈S,q i=r i) :
    jet z u q M cs S=jet z u r N cs S := by
  induction cs,S using jet_induct with
  | start => funext k;rw [jet,jet]
  | stepper c cs S ih jf =>
    funext k
    rw [jet_cons z u q M,jet_cons z u r N,ih hm hq]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := jf i hi (fun j hj => hm j (Finset.mem_of_mem_erase hj))
      (fun j hj => hq j (Finset.mem_of_mem_erase hj))
    simp only [e,walk,hm i hi,hq i hi]

theorem jet_omit {a : ι} (ha : a∉S) (hr : ∀ i,i≠a → q i=r i) :
    jet z u q M cs S=jet z u r M cs S :=
  jet_local (fun _ _ => Iff.rfl) (fun i hi => hr i (by rintro rfl;contradiction))

end UV.PairPlane.Diagonal
