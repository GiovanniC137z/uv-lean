import UV.HeatLinkSourceIdentification
import UV.RelativeChordGraphs

/-! Before routing, all of the original signed photon ports, charged
circulations, open-chain endpoint spins and contact marks are retained.
Every free inverse has zero geometric width, even on an empty open word. -/
noncomputable section
open Classical MeasureTheory Finset Real UV.SectorPlane UV.WilsonCharge
open scoped ENNReal Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)
open private allowed_read port_read from UV.HeatLinkSourceElimination
set_option maxHeartbeats 900000
/-- This matrix element starts directly with the marked Wilson phase at a
positive-valence vertex, with the unfixed lift z integrated over all of R⁴. -/
def relativeVertex (v : Visit G) (p : G.PhotonModes b) (q : OSFourSpace) (m σ : ℝ) :=
  let port := fun j => (D.momentum p (D.labels ⟨v,j⟩) : OSFourSpace)
  let pol := fun j => D.direction (D.labels ⟨v,j⟩)
  propagator m 0 q * ∫ z, (phase (q-∑ j,port j) z * ∏ j,chordLeg (pol j) (port j) 0 z) • spinKernel σ z

private theorem relative_phase_zero (k : OSFourSpace) : phase k 0=1 := by simp [phase]

theorem relative_vertex_read {σ : ℝ} (hσ : 0<σ) (v : Visit G) (p : G.PhotonModes b)
    (k off : OSFourSpace) (m : ℝ) :
    D.relativeVertex v p (k+off) m σ = (D.vertex v off p).blockAtWidths m 0 σ k := by
  let port := fun j => (D.momentum p (D.labels ⟨v,j⟩) : OSFourSpace)
  let pol := fun j => D.direction (D.labels ⟨v,j⟩)
  have read := straight_chord_fourier hσ pol port (k+off-∑ j,port j) 0
  simp only [sub_add_cancel,zero_add,relative_phase_zero,one_smul] at read
  unfold relativeVertex Vertex.blockAtWidths Vertex.contact
  dsimp only [vertex]
  congr 1
  refine read.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [port,pol,chordShift,zero_add,add_assoc]

/-- The position-space spin vertex for arbitrary row, column and photon momenta. -/
def relativeMatrix (y : WordModes G b) (v : Visit G) (k l : NormalReciprocalLattice b) (m σ : ℝ) :=
  propagator m 0 k * ∫ z,(phase l z*∏ j,chordLeg (D.direction (D.labels ⟨v,j⟩))
    (D.rawPort y (D.labels ⟨v,j⟩)) 0 z) • spinKernel σ z

def relativeWord (m σ r : ℝ) (y : WordModes G b) : ℂ := by
  classical
  let W := fun i => (D.relativeMatrix y (.inl ⟨i,0⟩) (y.loops i 0) (y.loops i (0+1)) m σ *
    normalOrderedWord (fun j : Fin (G.cycleLength i) => D.relativeMatrix y (.inl ⟨i,j.succ⟩) (y.loops i j.succ)
        (y.loops i (j.succ+1)) m σ)).trace
  let O := fun i => (normalOrderedWord (fun j : Fin (G.openLength i) => D.relativeMatrix y (.inr ⟨i,j⟩)
      (y.paths i j.castSucc) (y.paths i j.succ) m σ)*propagator m 0 (y.paths i (Fin.last _))) (D.row i) (D.column i)
  let edge := fun i => ((wilsonTransverseEntry (D.direction (.inl (i,true))) (D.direction (.inl (i,false))) (y.ends (i,true)) *
    photon r (y.ends (i,true)):ℝ):ℂ)
  exact if D.allowed y then (D.externalFactor r:ℂ)*((∏ i,edge i)*(∏ i,O i))*(∏ i,W i) else 0

private theorem relative_read_visit (y : WordModes G b) (v : Visit G) (k l : NormalReciprocalLattice b) {m σ : ℝ}
    (he : ∀ i,y.ends (i,false)= -y.ends (i,true)) (h : k-l=D.step v (freeModes y).1) :
    D.relativeMatrix y v k l m σ=D.relativeVertex v (freeModes y).1 k m σ := by
  have hl : (l:OSFourSpace)=(k:OSFourSpace)-∑ j,(D.momentum (freeModes y).1 (D.labels ⟨v,j⟩):OSFourSpace) := by
    have eq : l=k-D.step v (freeModes y).1 := by rw [←h]; abel
    simpa only [step,Submodule.coe_sub,Submodule.coe_sum] using congrArg (fun a : NormalReciprocalLattice b => (a:OSFourSpace)) eq
  simp only [relativeMatrix,relativeVertex,port_read D y he,hl]

theorem relative_word_read {σ : ℝ} (hσ : 0<σ) (m r : ℝ) (y : WordModes G b) (hy : D.allowed y) :
    D.relativeWord m σ r y=(D.externalFactor r:ℂ)*D.routing.termAtWidths m 0 σ r (freeModes y) := by
  obtain ⟨ep,cy,op⟩ := (allowed_read D y).mp hy
  obtain ⟨_,kl,ol⟩ := (D.solve_transfers ..).mp ⟨cy,op⟩
  let z := freeModes y
  have cl (i) (j) := D.relative_read_visit (m:=m) (σ:=σ) y (.inl ⟨i,j⟩) _ _ ep (cy i j)
  have oc (i) (j) := D.relative_read_visit (m:=m) (σ:=σ) y (.inr ⟨i,j⟩) _ _ ep ((op i).2.2 j)
  have out (i) (j : Fin (G.openLength i)) : (y.paths i j.castSucc:OSFourSpace)=
      (D.source i:OSFourSpace)+(D.openShift z.1 i j:OSFourSpace) := by
    rw [ol]; simp [routedChain,openShift,z,sub_eq_add_neg]
  have loop (i) (j : Fin (G.cycleLength i)) : (y.loops i j.succ:OSFourSpace)=
      (z.2 i:OSFourSpace)+(D.closedShift z.1 i j.succ:OSFourSpace) := by rw [kl i j.succ]; rfl
  simp only [relativeWord,if_pos hy,cl,oc,out,loop,fun i => (op i).2.1]
  simp only [Routing.termAtWidths,wilsonJointFactors,Routing.outerAtWidths,cycleAtWidths,
    chainAtWidths,openEntryAtWidths,routing,z]
  have atZero (i : Fin G.cycles) := D.relative_vertex_read hσ (.inl ⟨i,0⟩) (freeModes y).1 (y.loops i 0) 0 m
  simp only [add_zero] at atZero
  simp_rw [atZero,D.relative_vertex_read hσ]
  exact mul_assoc _ _ _

end UV.HeatLinkMarks.ChordGraph
