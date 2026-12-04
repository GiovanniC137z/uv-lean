import UV.HeatLinkSourceResults

/-! The hard cutoff is taken over the actual sewn photons and all charged
matrix row and column momenta of the determinant term. -/
noncomputable section
open Classical Finset UV.SectorPlane
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

private abbrev Coordinates (n : ℕ) := OSFourSpace × (Fin n→ℤ)
private def evaluate (p : G.PhotonModes b) : Coordinates G.photons →+ OSFourSpace where
  toFun a := a.1+∑ i,(a.2 i:ℝ) • (p i:OSFourSpace)
  map_zero' := by simp
  map_add' a b := by simp [add_smul,sum_add_distrib]; abel

private def shift (v : Visit G) : Coordinates G.photons :=
  ∑ j, let a := D.affineNegative (D.labels ⟨v,j⟩)
       (a.external,a.coeff)

private theorem shift_read (p : G.PhotonModes b) (v : Visit G) :
    evaluate p (D.shift v)= -(D.step v p:OSFourSpace) := by
  unfold shift step
  rw [map_sum,Submodule.coe_sum,←sum_neg_distrib]
  exact sum_congr rfl fun _ _ => D.negative_eval p _

private theorem partial_read (p : G.PhotonModes b) {n : ℕ} (marks : Fin n→Visit G) (j : Fin (n+1)) :
    evaluate p (Fin.partialSum (fun i => D.shift (marks i)) j) =
      -(Fin.partialSum (fun i => D.step (marks i) p) j:NormalReciprocalLattice b) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [Fin.partialSum_succ,Fin.partialSum_succ,map_add,ih,D.shift_read]
    simp [add_comm]

abbrev LineKey (G : Shape) := Fin G.photons ⊕ ((i : Fin G.cycles)×Fin (G.cycleLength i+1)) ⊕
  ((i : Fin G.openLines)×Fin (G.openLength i+1))

def line : LineKey G→InternalLine G
  | .inl i => ⟨⟨0,fun j => if i=j then 1 else 0⟩,fun _ => 0⟩
  | .inr (.inl ⟨i,j⟩) =>
    let a := Fin.partialSum (fun l : Fin (G.cycleLength i) => D.shift (.inl ⟨i,l.castSucc⟩)) j
    ⟨⟨a.1,a.2⟩,fun v => if i=v then 1 else 0⟩
  | .inr (.inr ⟨i,j⟩) =>
    let a := Fin.partialSum (fun l => D.shift (.inr ⟨i,l⟩)) j
    ⟨⟨(D.source i:OSFourSpace)+a.1,a.2⟩,fun _ => 0⟩

def internalMomentum (z : G.Modes b) : LineKey G→NormalReciprocalLattice b
  | .inl i => z.1 i
  | .inr (.inl ⟨i,j⟩) => (D.liftModes z).loops i j
  | .inr (.inr ⟨i,j⟩) => (D.liftModes z).paths i j

theorem line_read (z : G.Modes b) (key : LineKey G) :
    (D.line key).eval z=(D.internalMomentum z key:OSFourSpace) := by
  rcases key with i|⟨i,j⟩|⟨i,j⟩
  · simp [line,InternalLine.eval,AffineMomentum.eval,internalMomentum,ite_smul,apply_ite]
  · let marks := fun l : Fin (G.cycleLength i) => (Sum.inl ⟨i,l.castSucc⟩:Visit G)
    let a := Fin.partialSum (fun l => D.shift (marks l)) j
    have read := D.partial_read z.1 marks j
    change evaluate z.1 a= -((Fin.partialSum (fun l => D.step (marks l) z.1) j : NormalReciprocalLattice b):OSFourSpace) at read
    change evaluate z.1 a+(∑ l,((if i=l then 1 else 0:ℤ):ℝ) • (z.2 l:OSFourSpace))=_
    simp only [apply_ite,Int.cast_one,Int.cast_zero,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true,read]
    simp [internalMomentum,liftModes,closedShift,marks,add_comm]
    rfl
  · let marks := fun l : Fin (G.openLength i) => (Sum.inr ⟨i,l⟩:Visit G)
    let a := Fin.partialSum (fun l => D.shift (marks l)) j
    have read := D.partial_read z.1 marks j
    change evaluate z.1 a= -((Fin.partialSum (fun l => D.step (marks l) z.1) j : NormalReciprocalLattice b):OSFourSpace) at read
    change ((D.source i:OSFourSpace)+a.1+∑ l,(a.2 l:ℝ) • (z.1 l:OSFourSpace))+
      (∑ l,((0:ℤ):ℝ) • (z.2 l:OSFourSpace))=_
    simp only [Int.cast_zero,zero_smul,sum_const_zero,add_zero,add_assoc]
    change (D.source i:OSFourSpace)+evaluate z.1 a=_
    rw [read]
    rfl

def allLines (i : Fin (Fintype.card (LineKey G))) := D.line ((Fintype.equivFin (LineKey G)).symm i)

theorem hard_cutoff_read (R : ℝ) (z : G.Modes b) :
    hardInternal D.allLines R z =
      if ∃ i : LineKey G,R<‖(D.internalMomentum z i:OSFourSpace)‖ then 1 else 0 := by
  have eq : (∃ i,R<‖(D.allLines i).eval z‖) ↔ ∃ j : LineKey G,R<‖(D.internalMomentum z j:OSFourSpace)‖ := by
    simp only [allLines,D.line_read]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,h⟩
    · rintro ⟨j,h⟩
      exact ⟨(Fintype.equivFin (LineKey G)) j,by simpa only [Equiv.symm_apply_apply] using h⟩
  simp only [hardInternal,eq]

end UV.HeatLinkMarks.ChordGraph
